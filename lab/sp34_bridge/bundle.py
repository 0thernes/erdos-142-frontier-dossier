"""Create reproducible study archives from a checkout or an extracted study."""
from pathlib import Path
import gzip
import io
import tarfile
import zipfile
from hashlib import sha256

HERE = Path(__file__).resolve().parent
ITEMS = ('Bridge.lean', 'Bridge.tex', 'Bridge.pdf', 'README.md', 'replay.py',
         'verification.txt', 'bundle.py')
data = {f: (HERE / f).read_bytes() for f in ITEMS}
for name, relative in [('Doubling.lean', 'uniform_doubling'),
                       ('Envelope.lean', 'five_thirds'),
                       ('IntervalGrowth.lean', 'interval_growth'),
                       ('LICENSE', '..')]:
    p = HERE.parent / relative / name
    if not p.is_file():
        p = HERE / name
    data[name] = p.read_bytes()
    if name.endswith('.lean') and sha256(data[name]).hexdigest().encode() not in data['verification.txt']:
        raise ValueError(f'Unexpected source digest for {name}')
with zipfile.ZipFile('SP34-Bridge.zip', 'w') as z:
    for name, content in data.items():
        info = zipfile.ZipInfo(name, (2026, 12, 12, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        z.writestr(info, content, compress_type=zipfile.ZIP_DEFLATED)
with gzip.GzipFile('SP34-Bridge-arxiv.tar.gz', 'wb', mtime=0) as stream:
    with tarfile.open(fileobj=stream, mode='w') as archive:
        info = tarfile.TarInfo('Bridge.tex')
        info.size = len(data['Bridge.tex'])
        archive.addfile(info, io.BytesIO(data['Bridge.tex']))
for path in ('SP34-Bridge.zip', 'SP34-Bridge-arxiv.tar.gz'):
    print(sha256(Path(path).read_bytes()).hexdigest(), path)
