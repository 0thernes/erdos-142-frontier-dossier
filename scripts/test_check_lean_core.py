"""Negative controls for the Lean core reproduction protocol."""

from subprocess import CompletedProcess
import unittest

from scripts import check_lean_core as audit


class CoreTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (audit.LEAN / "VerifyAxioms.lean").read_text(encoding="utf-8")
        cls.ledger = audit.published_report()
        cls.lines = cls.ledger.splitlines()

    def test_compiler_revision(self):
        expected = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
        audit.check_compiler(CompletedProcess([], 0, expected + "\r\n"))
        for status, out in [(1, expected), (0, ""), (0, "0" * 40), (0, expected + " extra")]:
            with self.subTest(status=status, out=out), self.assertRaises(ValueError):
                audit.check_compiler(CompletedProcess([], status, out))

    def test_current_record(self):
        audit.verify_core()
        audit.verify_reports(self.source, self.ledger, self.ledger)

    def test_malformed_or_missing(self):
        for text in ("", "\n".join(self.lines[1:]), self.ledger + self.lines[0],
                     self.ledger + "unrelated warning\n",
                     self.ledger.replace("propext", "propext, propext", 1),
                     self.ledger.replace(self.lines[0].split("'")[1], "Other.name", 1)):
            with self.assertRaises(ValueError):
                audit.verify_reports(self.source, self.ledger, text)

    def test_ledger_is_not_an_allowlist(self):
        for axiom in ("sorryAx", "Lean.ofReduceBool", "Custom.assumption"):
            altered = self.ledger.replace("propext", axiom, 1)
            with self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.verify_reports(self.source, altered, altered)

    def test_dependency_and_query_drift(self):
        changed = self.ledger.replace("Classical.choice, ", "", 1)
        with self.assertRaisesRegex(ValueError, "Changed dependencies"):
            audit.verify_reports(self.source, self.ledger, changed)
        with self.assertRaisesRegex(ValueError, "Expected 51"):
            audit.verify_reports(self.source, changed, changed)
        with self.assertRaisesRegex(ValueError, "132 distinct"):
            audit.verify_reports(self.source + "\n#print axioms Other.name\n",
                                 self.ledger, self.ledger)

    def test_only_the_intended_failure_counts(self):
        expected = audit.NEGATIVE.replace(" is false", "\nis false\r\n")
        audit.check_negative(1, expected)
        for status, output in (
            (0, expected), (2, expected), (1, ""), (1, "unknown module prefix"),
            (1, expected.replace(" 17 ", " 18 ")), (1, expected + "error: syntax"),
            (1, expected.replace("decide", "simp")),
        ):
            with self.assertRaises(ValueError):
                audit.check_negative(status, output)


if __name__ == "__main__":
    unittest.main()
