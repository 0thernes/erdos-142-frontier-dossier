"""Fetch only pinned Lewis numerical data into this audit folder. Never import remote code."""
from pathlib import Path
import hashlib,urllib.request,json
p=Path(__file__).resolve().parent
pin='e17dfad0403a4ed5328a4df5310d5992dd9a7b61'
url='https://raw.githubusercontent.com/ZachL111/erdos-142/'+pin+'/tower-interpolation/heights.json'
with urllib.request.urlopen(url,timeout=30) as response:
    raw=response.read(180000)
if hashlib.sha256(raw).hexdigest()!='9325b28515740fabc994558b3e26906f2c9e1a9198d95fd0f65187d7d050b86f':
    raise ValueError("Unexpected heights digest")
arr=json.loads(raw)
assert len(arr)==4096 and all(type(x)==int and 0<=x<=10**22 for x in arr)
print(hashlib.sha256(raw).hexdigest(),len(raw),arr[:3])
(p/'heights.json').write_bytes(raw)
