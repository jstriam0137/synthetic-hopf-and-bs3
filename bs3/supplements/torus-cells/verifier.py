"""Compile the three downstream supplements and check their union recursively."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import runpy
import subprocess
import threading
import time
from zipfile import ZipFile, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
CORE = "1da1dc45ced03fe385a9d8379fe19a519bffbe56ddb29197d726763fae814a53"
SUPPLEMENT = "06b6e40a80bb055955544b26343d9b0829923ac57dadb8ccb17fca6d332a6d4c"
MOUNTS = {"hott":"HoTT", "br":"Octonionic", "local":"", "review":"External059"}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def save(path, data):
    temp = path.with_suffix(".new")
    temp.write_text(json.dumps(data, indent=2) + "\n")
    temp.replace(path)


def namespaced(name, mounts):
    root = next(m for m in mounts if name.startswith(m + "/"))
    return ".".join(filter(None, (mounts[root], name[len(root)+1:-2].replace("/", "."))))


def axioms(context):
    return set(context.split("* Axioms:\n", 1)[1].split("\n*", 1)[0].split())


def assumption_report(source, trace, permitted):
    declarations = re.findall(rb"^Print Assumptions\s+([\w.]+)\s*\.",source,re.M)
    blocks = re.finditer(r"^(?:Axioms:\n(.*?)|Closed under the global context\n)"
                         r"(?=Chars (\d+) - (\d+) \[Print)",trace,re.M|re.S)
    reports = {}
    for block in blocks:
        theorem = source[int(block[2]):int(block[3])].decode().split()[-1].rstrip(".")
        names = re.findall(r"^([\w.]+)\s+:",block[1] or "",re.M)
        if (block[1] and not names) or not all(any(q == n or q.endswith("." + n) for q in permitted) for n in names):
            raise ValueError(f"unrecognized assumptions for {theorem}: {names}")
        reports[theorem] = names
    if not declarations or set(reports) != {n.decode() for n in declarations}:
        raise ValueError("incomplete endpoint assumption reports")
    return reports


def run(args, state):
    job, result = args.job.resolve(), args.result.resolve()
    pkg, base, replay = job/"package", job/"replay/build", job/"replay"
    native = base/"source"
    if result.exists():
        raise FileExistsError(f"Choose a fresh result directory: {result}")
    if sha(args.core_zip) != CORE or sha(HERE/"sources.zip") != SUPPLEMENT:
        raise ValueError("unexpected release or supplement archive")
    if args.wait_state:
        while True:
            if not args.wait_state.exists():
                state("queued",core_status="awaiting supervisor",core_state_file=str(args.wait_state))
                time.sleep(15)
                continue
            s = load(args.wait_state)
            if Path(s["job"]).resolve() != job or s["sha256"] != CORE or s["engine"] != "no":
                raise ValueError("supervisor identifies a different core")
            if s["status"] in ("passed_within_budget", "checked_over_budget") and s.get("accepted_stock") is True:
                break
            if s["status"] == "failed":
                raise ValueError("core validation failed: " + str(s.get("error")))
            state("queued", core_status=s["status"], core_phase=s.get("phase", {}).get("status"))
            time.sleep(30)
    complete = load(replay/"complete-replay.json")
    audit = load(replay/"source-audit.json")
    record = load(base/"receipt.json")
    kernel = load(base/"steps.json")["kernel-no"]
    if (complete["exit"] != 0 or sha(replay/"source-audit.json") != complete["source_audit_sha256"] or
            kernel["exit"] != 0 or sha(base/"logs/kernel-no.log") != kernel["sha256"] or
            kernel["command"][kernel["command"].index("-bytecode-compiler")+1] != "no" or
            {"-norec", "-admit"}.intersection(kernel["command"]) or
            audit["closure_receipt_sha256"] != sha(base/"receipt.json") or
            load(base/"state.json")["status"] != "passed"):
        raise ValueError("core did not finish full stock checking and validation")
    for name, pin in complete["verified_files_sha256"].items():
        if sha(base/name) != pin:
            raise ValueError(f"core validation record changed: {name}")
    with ZipFile(args.core_zip) as z:
        for n in z.namelist():
            if not n.endswith("/") and hashlib.sha256(z.read(n)).hexdigest() != sha(pkg/n):
                raise ValueError(f"core package differs from frozen source: {n}")
    compiler = args.rocq.resolve()
    checker = compiler.with_name("rocqchk")
    for p in (compiler, checker, compiler.parents[1]/"lib/rocq-runtime/rocqworker"):
        if sha(p) != record["compiler"][p.name]:
            raise ValueError(f"unexpected compiler binary: {p.name}")
    result.mkdir(parents=True)
    logs = result/"logs"
    logs.mkdir()
    env = dict(os.environ)
    for k in ("COQPATH", "ROCQPATH", "COQLIB", "ROCQ_LIB", "ROCQLIB", "OCAMLRUNPARAM"):
        env.pop(k, None)
    env["PATH"] = str(compiler.parent) + ":" + env["PATH"]
    start = time.monotonic()
    cpu_start = resource.getrusage(resource.RUSAGE_CHILDREN)
    sample = runpy.run_path(str(pkg/"benchmark.py"))["sample"]
    stop = threading.Event()
    peak = [0,0]
    def monitor():
        with (result/"resources.csv").open("w") as f:
            f.write("seconds,tree_rss_kib,tree_swap_kib\n")
            while not stop.is_set():
                rss, swap = sample(os.getpid())
                peak[:] = max(rss,peak[0]), max(swap,peak[1])
                f.write(f"{time.monotonic()-start:.3f},{rss},{swap}\n")
                f.flush()
                stop.wait(.25)
    t = threading.Thread(target=monitor,daemon=True)
    t.start()
    steps = []
    def execute(label, argv, ocaml):
        e = dict(env)
        if ocaml:
            e["OCAMLRUNPARAM"] = ocaml
        cmd = ["/usr/bin/prlimit", "--as=8589934592", "--", *argv]
        log = logs/(label.replace("/","__")+".log")
        state(label, run_seconds=time.monotonic()-start, completed_steps=len(steps))
        since = time.monotonic()
        with log.open("wb") as log_stream:
            rc = subprocess.run(cmd,cwd=result,env=e,stdout=log_stream,stderr=subprocess.STDOUT).returncode
        steps.append(dict(name=label,command=cmd,log=log.name,sha256=sha(log),ocamlrunparam=ocaml,
                          seconds=time.monotonic()-since,exit=rc))
        save(result/"steps.json", steps)
        if rc:
            raise RuntimeError(f"{label} failed with {rc}; see {log}")
        return log
    try:
        with ZipFile(HERE/"sources.zip") as z:
            spec = json.loads(z.read("manifest.json"))
            expected = spec["sources"]
            if spec["core"] != CORE:
                raise ValueError("supplement targets another core")
            staged = {}
            native_names = {namespaced(n,MOUNTS):n for n in record["source_sha256"]}
            for name, pin in expected.items():
                data = z.read(name)
                if hashlib.sha256(data).hexdigest() != pin:
                    raise ValueError(name)
                logical = namespaced(name,spec["mounts"])
                if logical in native_names:
                    if record["source_sha256"][native_names[logical]] != pin:
                        raise ValueError(f"conflicting source for core logical name {logical}")
                    continue
                path = result/name
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_bytes(data)
                staged[name] = pin
        flags = []
        for mounts, tree in ((MOUNTS,native),(spec["mounts"],result)):
            for prefix, ns in mounts.items():
                if (tree/prefix).is_dir():
                    flags.extend(["-R" if ns == "HoTT" else "-Q",str(tree/prefix),ns])
        dep = execute("dependencies",[str(compiler),"dep",*flags,*sorted(staged)],None)
        graph, ingress = {}, {}
        for line in dep.read_text().splitlines():
            lhs, sep, rhs = line.partition(":")
            if not sep or not lhs.split() or not lhs.split()[0].endswith(".vo"):
                continue
            n = lhs.split()[0][:-3]+".v"
            graph[n], ingress[n] = [], []
            for f in rhs.split():
                if not f.endswith(".vo"):
                    continue
                path = (result/f).resolve().with_suffix(".v")
                if path.is_relative_to(native):
                    ingress[n].append(str(path.relative_to(native)))
                elif path.is_relative_to(result) and str(path.relative_to(result)) in staged:
                    graph[n].append(str(path.relative_to(result)))
                else:
                    raise ValueError(f"unexpected dependency path: {f}")
        ordered = []
        def visit(n):
            if n not in ordered:
                for k in graph[n]:
                    visit(k)
                ordered.append(n)
        for root in spec["roots"]:
            visit(root)
        if set(ordered) != set(staged):
            raise ValueError("unreachable or missing supplementary sources")
        parent_graph = load(base/"inputs.json")["graph"]
        imported = set()
        def reach(n):
            if n not in imported:
                imported.add(n)
                for k in parent_graph[n]:
                    reach(k)
        for deps in ingress.values():
            for n in deps:
                reach(n)
        incoming = {"core/"+n:dict(source=record["source_sha256"][n],obj=record["checked_objects"][n]) for n in sorted(imported)}
        def check_hashes(manifest):
            for rel,pins in manifest.items():
                which, sub = rel.split("/",1)
                source = (native if which == "core" else result)/sub
                if sha(source)!=pins["source"] or sha(source.with_suffix(".vo"))!=pins["obj"]:
                    raise ValueError(f"changed proof input: {rel}")
        check_hashes(incoming)
        manifest = dict(incoming)
        for n in ordered:
            execute(n,[str(compiler),"compile","-q","-time","-noinit","-indices-matter","-disallow-sprop",*flags,n],"o=20,O=50")
            manifest["supplement/"+n] = dict(source=staged[n],obj=sha((result/n).with_suffix(".vo")))
        check_hashes(manifest)
        save(result/"union-manifest.json",manifest)
        log = execute("recursive",[str(checker),"-indices-matter","-o","-bytecode-compiler","no",
                                    *flags,*spec["roots"].values()],kernel.get("ocamlrunparam"))
        trace = log.read_text(errors="replace")
        objects = {(result/x).resolve() for x in re.findall(r"\bintern ([^\s]+\.vo)\s",trace)}
        wanted = {(native/n).with_suffix(".vo") for n in imported} | {(result/n).with_suffix(".vo") for n in ordered}
        if objects != wanted or "Modules were successfully checked" not in trace:
            raise ValueError("recursive kernel trace differs from the manifest")
        context = trace.rpartition("CONTEXT SUMMARY")[2]
        for term in ("* Theory: Set is predicative", "* Theory: Rewrite rules are not allowed",
                     "* Constants/Inductives relying on type-in-type: <none>",
                     "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
                     "* Inductives whose positivity is assumed: <none>"):
            if term not in context:
                raise ValueError(f"kernel context missing {term}")
        if not axioms(context) <= axioms((base/"kernel-context.txt").read_text()):
            raise ValueError("new axioms in the supplementary closure")
        reports = {name:assumption_report((result/name).read_bytes(),(logs/(name.replace("/","__")+".log")).read_text(),axioms(context))
                   for name in spec["roots"]}
        save(result/"endpoint-assumptions.json",reports)
        (result/"kernel-context.txt").write_text(context)
        check_hashes(manifest)
        cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
        report = dict(scope="fresh downstream supplements over previously validated optimized BS3 core objects",
                      core_archive_sha256=CORE,supplement_archive_sha256=SUPPLEMENT,
                      core_validation_sha256=sha(replay/"complete-replay.json"),driver_sha256=sha(Path(__file__)),
                      version=record["version"],compiler=record["compiler"],roots=spec["roots"],compiled=len(ordered),
                      imported=len(imported),checked=len(objects),union_sha256=sha(result/"union-manifest.json"),
                      kernel_log_sha256=sha(log),kernel_axioms=sorted(axioms(context)),seconds=time.monotonic()-start,
                      endpoint_assumptions_sha256=sha(result/"endpoint-assumptions.json"),
                      user_seconds=cpu.ru_utime-cpu_start.ru_utime,system_seconds=cpu.ru_stime-cpu_start.ru_stime,
                      aggregate_rss_peak_kib=peak[0],aggregate_swap_peak_kib=peak[1])
        save(result/"receipt.json",report)
    finally:
        stop.set()
        t.join()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--job",required=True,type=Path)
    p.add_argument("--core-zip",required=True,type=Path)
    p.add_argument("--result",required=True,type=Path)
    p.add_argument("--rocq",required=True,type=Path)
    p.add_argument("--wait-state",type=Path)
    p.add_argument("--publish",required=True,type=Path)
    a=p.parse_args()
    a.publish.mkdir(parents=True,exist_ok=True)
    def state(status,**kw):
        save(a.publish/"state.json",dict(status=status,job=str(a.job),result=str(a.result),pid=os.getpid(),**kw))
    try:
        run(a,state)
    except Exception as exc:
        state("failed",error=str(exc))
        raise
    report=load(a.result/"receipt.json")
    with ZipFile(a.publish/"evidence.zip","x",ZIP_DEFLATED) as z:
        for path in [*a.result.glob("*.json"),*a.result.glob("*.csv"),a.result/"kernel-context.txt",*(a.result/"logs").glob("*.log")]:
            z.write(path,path.relative_to(a.result))
    save(a.publish/"receipt.json",report)
    state("passed",checked=report["checked"],seconds=report["seconds"],evidence_sha256=sha(a.publish/"evidence.zip"))


if __name__=="__main__":
    main()
