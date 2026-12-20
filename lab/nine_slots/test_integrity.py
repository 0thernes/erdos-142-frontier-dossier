"""Test private copies of the data, leaving the study and its imports untouched."""
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import unittest

import replay


class Integrity(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory(dir=os.getenv('NINE_BUILD_ROOT'))
        self.addCleanup(temp.cleanup)
        root = replay.ROOT
        copy = Path(temp.name)/root.name
        copy.mkdir()
        sources,_ = replay.verify_sources()
        for path in [root/'SHA256SUMS', *sources.values()]:
            target = copy.parent/path.relative_to(root.parent)
            target.parent.mkdir(exist_ok=True)
            shutil.copyfile(path,target)
        self.addCleanup(setattr,replay,'ROOT',root)
        replay.ROOT = copy
        self.manifest = copy/'SHA256SUMS'
        self.lines = self.manifest.read_text('utf8').splitlines()
        replay.verify_sources()

    def write_manifest(self, lines):
        self.manifest.write_text('\n'.join(lines)+'\n',encoding='utf8',newline='\n')

    def replace_and_rehash(self, name, data):
        (replay.ROOT/name).write_bytes(data)
        self.write_manifest([hashlib.sha256(data).hexdigest()+'  '+name
                             if line.endswith('  '+name) else line for line in self.lines])

    def test_each_omission(self):
        for i,row in enumerate(self.lines):
            with self.subTest(row=row):
                self.write_manifest(self.lines[:i]+self.lines[i+1:])
                with self.assertRaisesRegex(RuntimeError,'manifest mismatch'):
                    replay.verify_sources()

    def test_duplicate(self):
        self.write_manifest(self.lines+[self.lines[0]])
        with self.assertRaises(RuntimeError):
            replay.verify_sources()

    def test_changed_diagnostic(self):
        (replay.ROOT/'test_seven.py').write_bytes(b'pass\n')
        with self.assertRaisesRegex(RuntimeError,'test_seven'):
            replay.verify_sources()

    def test_changed_import(self):
        (replay.ROOT.parent/'signed_slots'/'Signed.lean').write_bytes(b'import Std\n')
        with self.assertRaisesRegex(RuntimeError,'Signed'):
            replay.verify_sources()

    def test_dropped_import(self):
        data = (replay.ROOT/'imports.txt').read_bytes().splitlines(keepends=True)
        self.replace_and_rehash('imports.txt',b''.join(data[1:]))
        with self.assertRaisesRegex(RuntimeError,'fourteen'):
            replay.verify_sources()

    def test_rehashed_toolchain(self):
        self.replace_and_rehash('lean-toolchain',b'leanprover/lean4:stable\n')
        with self.assertRaisesRegex(RuntimeError,'wrong toolchain'):
            replay.verify_sources()

    def test_rehashed_obsolete_paper(self):
        paper = (replay.ROOT/'Nine.tex').read_bytes()
        self.replace_and_rehash('Nine.tex',paper.replace(b'hypothesis is false',b'hypothesis is unresolved'))
        with self.assertRaisesRegex(RuntimeError,'paper no longer records'):
            replay.verify_sources()


if __name__ == '__main__':
    unittest.main(verbosity=2)
