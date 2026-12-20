"""Positive and negative controls for the published 19,18,18 transcript."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent


class TranscriptTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)
        self.ref = self.cwd / "classes.txt"
        self.rows = (HERE / "classes.txt").read_text(encoding="ascii").splitlines()
        self.ref.write_bytes((HERE / "classes.txt").read_bytes())
        shutil.copyfile(HERE / "representatives.txt", self.cwd / "representatives.txt")

    def verify(self, *args, error=None):
        result = subprocess.run([sys.executable, "-I", "-O", "-B", str(HERE / "verify.py"), *args],
                                cwd=self.cwd, capture_output=True, text=True)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("terminal tests 2906686455", result.stdout)
            if args:
                self.assertIn("All submitted counters match", result.stdout)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("ValueError: " + error, result.stderr)

    def test_partition_and_line_endings(self):
        for i in (0, 1):
            out = self.cwd / str(i)
            out.write_bytes("\r\n".join(reversed(self.rows[i::2])).encode("ascii"))
        self.verify("1", "0")

    def test_balanced_edit_preserves_every_total(self):
        # Add a terminal test to one row and remove one from another.
        # Keep union<=45 counts valid and all pair/depth totals intact.
        donor = next(i for i, r in enumerate(self.rows)
                     if int(r.split()[3]) > int(r.split()[4]))
        for index, delta in ((donor, -1), ((donor + 1) % len(self.rows), 1)):
            fields = self.rows[index].split()
            fields[3] = str(int(fields[3]) + delta)
            self.rows[index] = " ".join(fields)
        self.ref.write_text("\n".join(self.rows), encoding="ascii")
        self.verify(error="reference transcript digest")

    def test_changed_total(self):
        fields = self.rows[0].split()
        fields[3] = str(int(fields[3]) + 1)
        self.rows[0] = " ".join(fields)
        self.ref.write_text("\n".join(self.rows), encoding="ascii")
        self.verify(error="terminal totals")

    def test_duplicate(self):
        with self.ref.open("a", encoding="ascii") as log:
            log.write(self.rows[0] + "\n")
        self.verify(error="duplicate or invalid index")

    def test_incomplete(self):
        self.ref.write_text("\n".join(self.rows[1:]), encoding="ascii")
        self.verify(error="only 11862 classes")

    def test_reference_is_not_a_new_log(self):
        self.verify("classes.txt", error="reference supplied as a replay")

    def test_witness(self):
        (self.cwd / "witness.txt").touch()
        self.verify(error="inspect witness")

    def test_witness_in_replay_directory(self):
        subdir = self.cwd / "part"
        subdir.mkdir()
        (subdir / "witness.txt").touch()
        shutil.copyfile(self.ref, subdir / "run.log")
        self.verify("part/run.log", error="witness beside replay log")


if __name__ == "__main__":
    unittest.main(verbosity=2)
