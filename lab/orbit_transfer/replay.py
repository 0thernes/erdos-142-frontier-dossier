from pathlib import Path
import argparse, hashlib, os, re, subprocess, tempfile, time

HERE = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
SUPPORT = {
    "power_residual": "Interval Envelope Criterion Rigidity Cesaro Oscillation",
    "order_criterion": "GeneralRigid Calibrate Linear Slope Sparse Converse Identify Order Product Smooth Signed Lower Corollary",
    "cube_orbits": "Orbit",
}
STUDY = "Phases Transfer Mixed OneChain Prefix Balance Calibration Rank17 Packing SquareBound".split()
def sources(lab):
    modules = [lab / folder / (name + ".lean") for folder, names in SUPPORT.items()
               for name in names.split()]
    return modules + [HERE / (name + ".lean") for name in STUDY]

def check(source, lines):
    expected = re.findall(r"^#print axioms (\w+)",source,re.M)
    if not expected or re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b",source):
        raise ValueError("Invalid source or missing dependency report")
    names = []
    for line in lines:
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        if not m or not set(m[2].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
            raise ValueError("Unexpected Lean output " + line)
        names.append(m[1].split(".")[-1])
    if names != expected:
        raise ValueError((names,expected))

def verify_sources(files, manifest=HERE / "sources.sha256"):
    """Read each file once. Only these checked bytes may be staged for Lean."""
    pins = {}
    for row in manifest.read_text(encoding="utf8").splitlines():
        digest, name = row.split()
        if name in pins:
            raise ValueError("Duplicate source pin for " + name)
        pins[name] = digest
    if len(files) != 30 or len(pins) != 30 or set(pins) != {p.name for p in files}:
        raise ValueError("Source inventory mismatch")
    snapshots = {}
    for p in files:
        raw = p.read_bytes()
        if hashlib.sha256(raw).hexdigest() != pins[p.name]:
            raise ValueError("Source revision mismatch for " + str(p))
        snapshots[p] = raw
    return snapshots


def stage_source(directory, source, snapshots):
    target = Path(directory) / source.name
    target.write_bytes(snapshots[source])
    return target

def main():
    p=argparse.ArgumentParser(description="Validate and recompile the interval and single-chain study")
    default=HERE.parent

    p.add_argument("--lab", type=Path, default=default)
    p.add_argument("--mathlib",type=Path,required=True)
    p.add_argument("--lean",default="lean")
    p.add_argument("--check-only",action="store_true",help="Validate sources and pins only, skip compilation")
    p.add_argument("--packing-only",action="store_true",help="Only compile Interval and the three separated-point modules")
    args=p.parse_args()
    files=sources(args.lab.resolve())
    snapshots = verify_sources(files)
    lib=args.mathlib.resolve()
    if subprocess.check_output(["git","-C",str(lib),"rev-parse","HEAD"],text=True).strip()!=PIN:
        raise ValueError("Mathlib pin mismatch")
    subprocess.run(["git","-C",str(lib),"diff","--quiet","HEAD","--"],check=True)
    version=subprocess.check_output([args.lean,"--version"],text=True).strip()
    if "version 4.35.0," not in version:
        raise ValueError(version)
    print(version, PIN, "30 source hashes matched",flush=True)
    if args.check_only:
        return
    expected=(HERE/"axioms.txt").read_text(encoding="utf8").splitlines()
    if args.packing_only:
        files=[files[0], *files[-3:]]
        expected=[s for s in expected if s.startswith("'Rank17.") or s.startswith("'Defect142.almost'") or s.startswith("'Defect142.rk_pos'")]
    with tempfile.TemporaryDirectory() as tmp:
        modules=[str(p/".lake/build/lib/lean") for p in [lib,*sorted((lib/".lake/packages").iterdir())] if p.is_dir()]
        env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=os.pathsep.join([tmp,*modules]))
        reports=[]
        for src in files:
            file = stage_source(tmp, src, snapshots)
            for attempt in range(5):
                run=subprocess.run([args.lean,"-j1","-DwarningAsError=true","-o",file.stem+".olean",file.name],
                                   cwd=tmp,env=env,capture_output=True,encoding="utf8")
                if run.returncode==0 or "failed to read file" not in run.stdout+run.stderr:
                    break
                time.sleep(2**attempt)
            if run.returncode!=0 or run.stderr:
                raise SystemExit(run.stdout+run.stderr)
            lines=run.stdout.splitlines()
            check(snapshots[src].decode("utf-8-sig"),lines)
            reports+=lines
            print(src.name,len(lines),flush=True)
    if reports!=expected:
        raise ValueError("Dependency report mismatch")
    print("Verified",len(files),"modules and",len(reports),"dependency reports")

if __name__=="__main__":
    main()
