"""Check the extensions through degree thirteen over a trusted through-eleven build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOTS = ("extra", "local", "client", "source", "cubical")
FLAGS = ["--safe", "--guardedness", "--no-default-libraries"]
RTS = ["-N1", "-F1.22", "-A32M", "-c", "-M19600M", "-s"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check(base, out, agda, entry, files):
    src = out / "src"
    for name in files:
        dest = src / name
        if not dest.exists():
            shutil.copyfile(HERE / "src" / name, dest)
        require(sha(dest) == files[name], "Source mismatch " + name)
    env = dict(os.environ, XDG_DATA_HOME=str(base / "data"), AGDA_DIR=str(base / "config"))
    for key in ("Agda_datadir", "AGDA_DATA", "AGDA_DATADIR", "GHCRTS"):
        env.pop(key, None)
    cmd = [str(agda), *FLAGS, "--library-file=" + str(base / "config/libraries"),
           "-i", str(src), *(v for r in ROOTS for v in ("-i", r)),
           str(src / (entry + ".agda")), "+RTS", *RTS, "-RTS"]
    log = out / (entry + ".log")
    print("Checking", entry, flush=True)
    start = time.monotonic()
    with log.open("wb") as stream:
        proc = subprocess.Popen(cmd, cwd=base, env=env, stdout=stream, stderr=subprocess.STDOUT)
        _, code, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(code)
    elapsed = round(time.monotonic() - start, 3)
    require(proc.returncode == 0, "Agda failed, see " + str(log))
    text = log.read_text()
    require(not any(str(src) in line and "warning:" in line for line in text.splitlines()),
            "Local warning, see " + str(log))
    fresh = set(re.findall(r"^\s*Checking (\S+) \(", text, re.M))
    for f in files:
        require((src / f).with_suffix(".agdai").is_file(), "Missing interface for " + f)
    def counter(label):
        match = re.search(r"([0-9,]+) bytes " + label, text)
        return int(match.group(1).replace(",", "")) if match else None
    return dict(entry=entry, modules=len(files),
                fresh_modules=sum(Path(f).stem in fresh for f in files),
                source_lines=sum(len((src / f).read_text().splitlines()) for f in files),
                elapsed_seconds=elapsed, peak_rss_kib=usage.ru_maxrss,
                cpu_seconds=round(usage.ru_utime + usage.ru_stime, 3),
                allocated_bytes=counter("allocated in the heap"),
                max_residency_bytes=counter("maximum residency"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("runtime", "base", "output"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--full", action="store_true", help="Also check the independent supplements")
    args = parser.parse_args()
    base, out, agda = args.base.resolve(), args.output.resolve(), args.runtime.resolve() / "agda"
    manifest = json.loads((HERE / "sources.json").read_bytes())
    prior = json.loads((base / "receipt.json").read_bytes())
    require(not out.is_relative_to(base), "Output must be outside the input build")
    require(prior["status"] == "verified" and prior["entry"] == "HigherStems"
            and prior["compiler_sha256"] == sha(agda) == manifest["compiler_sha256"],
            "Expected the verified through-eleven build and matching Agda")
    inventory = {n: v["sha256"] for n, v in prior["modules"].items()}
    require(hashlib.sha256(json.dumps(inventory, sort_keys=True).encode()).hexdigest()
            == manifest["base_sha256"], "Unexpected through-eleven sources")
    for n, h in inventory.items():
        require(sha(base / "extra" / (n + ".agda")) == h, "Changed dependency " + n)
    files = {f.name: sha(f) for f in sorted((HERE / "src").glob("*.agda"))}
    require(files == manifest["modules"], "Extension sources differ from the manifest")
    out.mkdir(parents=True, exist_ok=False)
    (out / "src").mkdir()
    core = {f: files[f] for f in manifest["core"]}
    reports = [check(base, out, agda, "ThroughThirteen", core)]
    if args.full:
        reports.append(check(base, out, agda, "AllThroughThirteen", files))
    result = dict(status="verified", entry=reports[-1]["entry"], compiler_sha256=sha(agda),
                  manifest_sha256=sha(HERE / "sources.json"), flags=FLAGS, runtime=RTS,
                  checks=reports)
    (out / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
