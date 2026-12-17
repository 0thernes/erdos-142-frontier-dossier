"""Replay the self-contained common-cut theorem against prebuilt Mathlib v4.35.0."""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, sys

here = Path(__file__).resolve().parent
pin = "56a005855ea17e0b0958f73ec801ae140b0a1679"
toolchain = "leanprover/lean4:v4.35.0"
names = ["quarter_windows","variable_blocks_late","variable_blocks_liminf"]
expected = {"propext","Classical.choice","Quot.sound"}

def require(condition, why):
    if not condition:
        raise SystemExit(why)

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib",type=Path,required=True)
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    revision = subprocess.check_output(["git","--no-optional-locks","-C",str(lib),"rev-parse","HEAD"],text=True).strip()
    require(revision==pin,"Unexpected Mathlib revision " + revision)
    src = here/"QuarterWindows.lean"
    content = src.read_bytes()
    require(not re.search(rb"\b(sorry|admit|native_decide|axiom|unsafe)\b",content),"Forbidden token")
    print("Mathlib",revision)
    print("Lean source SHA-256",hashlib.sha256(content).hexdigest(),flush=True)
    subprocess.run([sys.executable,"-I","-B",str(here/"finite.py")],check=True)
    deps = [lib,*sorted((lib/".lake/packages").iterdir())]
    paths = [p/".lake/build/lib/lean" for p in deps if p.is_dir()]
    require((paths[0]/"Mathlib/Combinatorics/Additive/AP/Three/Behrend.olean").is_file(),"Build the Behrend module first")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str,paths)))
    cmd = ["lean","+"+toolchain]
    version = subprocess.check_output([*cmd,"--version"],env=env,text=True).strip()
    require("version 4.35.0" in version,version)
    print(version,flush=True)
    result = subprocess.run([*cmd,"-j1","-M2500","-DwarningAsError=true",src.name],cwd=here,env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
    print(result.stdout,flush=True)
    require(result.returncode==0, "Lean exit " + str(result.returncode))
    require(content==src.read_bytes(),"Source changed during checking")
    for name in names:
        rows = re.findall(r"'Splice\."+name+r"' depends on axioms: \[([^]]*)\]",result.stdout)
        require(len(rows)==1 and set(rows[0].split(", "))==expected, "Axiom check failed for "+name)
    print("PASS three declarations and their axiom dependencies")

if __name__=="__main__":
    run()
