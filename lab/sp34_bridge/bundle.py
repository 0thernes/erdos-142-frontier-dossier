from pathlib import Path
import hashlib, zipfile, tarfile
files=['Bridge.lean','Bridge.tex','Bridge.pdf','README.md','replay.py','verification.txt','Doubling.lean','Envelope.lean','IntervalGrowth.lean']
for f in files:
    data=Path(f).read_bytes()
    if f.endswith('.pdf'):
        assert data.startswith(b'%PDF-')
    else:
        assert b'\r' not in data, f
with zipfile.ZipFile('SP34-Bridge.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in files:
        z.write(f)
with zipfile.ZipFile('SP34-Bridge.zip') as z:
    assert z.testzip() is None
    assert [z.read(f) for f in files]==[Path(f).read_bytes() for f in files]
with tarfile.open('SP34-Bridge-arxiv.tar.gz','w:gz') as a:
    a.add('Bridge.tex')
with tarfile.open('SP34-Bridge-arxiv.tar.gz','r:gz') as a:
    assert a.extractfile('Bridge.tex').read()==Path('Bridge.tex').read_bytes()
for f in ['SP34-Bridge.zip','SP34-Bridge-arxiv.tar.gz']:
    print(f, hashlib.sha256(Path(f).read_bytes()).hexdigest())
