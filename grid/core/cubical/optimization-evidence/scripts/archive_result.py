"""Verify an optimized laptop run against its independently validated baseline and archive it."""
import argparse
import csv
from collections import Counter
import hashlib
import json
from pathlib import Path
import zipfile

from stage import ZIP_SHA


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def bytes_hash(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("baseline","candidate","evidence","output"):
        parser.add_argument(arg,type=Path)
    a=parser.parse_args()
    p=a.candidate; ev=a.evidence
    assert file_hash(a.baseline)==ZIP_SHA
    assert not any(p.rglob("*.agdai"))
    state=json.loads((ev/"state.json").read_text())
    receipt=json.loads((ev/"receipt.json").read_text())
    assert state["status"]=="passed" and receipt["acceptance"]=="passed" and receipt["proof_check_succeeded"]
    assert receipt["under_7200_seconds"] and receipt["graph_edges_match"] and receipt["sources_rehashed_after_validation"]
    assert not (receipt["missing_fresh_source_checks"] or receipt["unexpected_nonbuiltin_modules"] or receipt["exit_code"])
    assert receipt["source_manifest_sha256"]==state["source_manifest_sha256"]==file_hash(p/"manifest.json")
    man=json.loads((p/"manifest.json").read_text())
    for rel,digest in man["files"].items():
        assert file_hash(p/rel)==digest,rel
    for rel,digest in receipt["compiler_logs_sha256"].items():
        assert file_hash(ev/rel)==digest,rel
    assert file_hash(ev/"receipt.json")==state["receipt_sha256"]
    inv=json.loads((p/"evidence/inventory.json").read_text())["modules"]
    with zipfile.ZipFile(a.baseline) as baseline:
        prefix="uniform-hopf/agda/"
        original=json.loads(baseline.read(prefix+"manifest.json"))
        original_inventory=json.loads(baseline.read(prefix+"evidence/inventory.json"))["modules"]
        assert set(inv)==set(original_inventory) and (p/"evidence/compiler-graph.dot").read_bytes()==baseline.read(prefix+"evidence/compiler-graph.dot")
        old_proofs={k:v for k,v in original["files"].items() if k.endswith(".agda")}
        new_proofs={k:v for k,v in man["files"].items() if k.endswith(".agda")}
        assert set(old_proofs)==set(new_proofs) and len(old_proofs)==receipt["source_modules_checked_in_logs"]==782
        assert original["builtin_files"]==man["builtin_files"] and original["compiler_sha256"]==man["compiler_sha256"]
        for key in ("clients","endpoints","scope","client"):
            assert original["build"][key]==man["build"][key]
        for path in man["build"]["clients"]+man["build"]["endpoints"]:
            assert old_proofs[path]==new_proofs[path]
        assert all(old_proofs[f]==new_proofs[f] for f in old_proofs if f.startswith("dependencies/"))
        changes={k:{"old":old_proofs[k],"new":v} for k,v in new_proofs.items() if old_proofs[k]!=v}
        # The release declares an identical dependency inventory and foundation/options information.
        for m,entry in inv.items():
            assert {k:v for k,v in entry.items() if k!="sha256"}=={k:v for k,v in original_inventory[m].items() if k!="sha256"},m
        baseline_receipt_path="uniform-hopf/validation/agda-names-20261120T203654Z/evidence/receipt.json"
        orig_evidence=baseline.read(baseline_receipt_path)
        previous=json.loads(orig_evidence)
        assert previous["source_modules_checked_in_logs"]==782 and previous["graph_edges_match"]
        reference=float(previous["seconds"])
        assert abs(reference-4808.796809953987)<0.001
        with (ev/"windows-memory.csv").open() as host:
            rows=list(csv.DictReader(host))
        used=[int(row["pagefile_total_kib"])-int(row["pagefile_free_kib"]) for row in rows]
        assert used
        assert previous["source_manifest_sha256"]==bytes_hash(baseline.read(prefix+"manifest.json"))
        project_paths=[item["source"] for item in inv.values() if item["layer"]=="project"]
        old_project_bytes=sum(baseline.getinfo(prefix+s).file_size for s in project_paths)
        new_project_bytes=sum((p/s).stat().st_size for s in project_paths)
        audit={"baseline_zip_sha256":ZIP_SHA,"baseline_receipt":baseline_receipt_path,"baseline_receipt_sha256":bytes_hash(orig_evidence),
               "candidate_manifest_sha256":file_hash(p/"manifest.json"),"candidate_receipt_sha256":state["receipt_sha256"],
               "baseline_seconds":reference,"candidate_seconds":receipt["seconds"],"outer_seconds":state["inclusive_seconds"],
               "improvement_seconds":reference-receipt["seconds"],"speedup":reference/receipt["seconds"],
               "reduction_percent":100*(1-receipt["seconds"]/reference),"changed_proof_sources":changes,
               "source_layers":dict(Counter(entry["layer"] for entry in inv.values())),
               "graph_identical_to_baseline":True,"portable_build_command":"AGDA=/path/to/pinned/agda python3 build.py",
               "proof_sources":782,"public_endpoints":man["build"]["endpoints"],"external_clients":man["build"]["clients"],
               "peak_sampled_aggregate_process_rss_kib":receipt["peak_sampled_aggregate_rss_kib"],
               "baseline_peak_sampled_aggregate_rss_kib":previous["peak_sampled_aggregate_rss_kib"],
               "project_source_count":len(project_paths),"baseline_project_bytes":old_project_bytes,
               "candidate_project_bytes":new_project_bytes,
               "candidate_user_seconds":receipt["user_seconds"],"candidate_system_seconds":receipt["system_seconds"],
               "baseline_user_seconds":previous["user_seconds"],"baseline_system_seconds":previous["system_seconds"],
               "peak_sampled_process_swap_kib":receipt["peak_sampled_process_swap_kib"],
               "wsl_swap_before":receipt["swap_before"],"wsl_swap_after":receipt["swap_after"],
               "windows_system_pagefile_kib":{"first":used[0],"last":used[-1],"max":max(used),
                   "min_free_physical_kib":min(int(row["free_ram_kib"]) for row in rows),"samples":len(rows),
                   "first_utc":rows[0]["utc"],"last_utc":rows[-1]["utc"]},
               "licenses_and_context":"Parent notices and shared documentation come from the exact baseline ZIP. The tested package retains its authenticated historical laptop-evidence; the optimized run is under optimization-evidence."}
        a.output.parent.mkdir(exist_ok=True,parents=True)
        audit_bytes=(json.dumps(audit,ensure_ascii=False,indent=2)+"\n").encode()
        (ev/"optimization-audit.json").write_bytes(audit_bytes)
        with zipfile.ZipFile(a.output,"x",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as output:
            all_hashes={}
            def add(name,data):
                relative=name.removeprefix("uniform-hopf/")
                assert relative!=name and relative not in all_hashes
                all_hashes[relative]=bytes_hash(data)
                info=zipfile.ZipInfo(name,(2026,11,21,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
                info.external_attr=0o100644<<16
                output.writestr(info,data)
            for name in baseline.namelist():
                rel=name.removeprefix("uniform-hopf/")
                if name.endswith("/") or not (rel.startswith("docs/") or rel in ("LICENSE","THIRD-PARTY-NOTICES.md","STATUS.md")):
                    continue
                add(name,baseline.read(name))
            for path in sorted(k for k in p.rglob("*") if k.is_file() and "__pycache__" not in k.parts):
                add(prefix+path.relative_to(p).as_posix(),path.read_bytes())
            for path in sorted(k for k in ev.iterdir() if k.is_file()):
                add("uniform-hopf/optimization-evidence/"+path.name,path.read_bytes())
            add("uniform-hopf/optimization-evidence/baseline/receipt.json",orig_evidence)
            for path in sorted(Path(__file__).parent.glob("*.py")):
                if path.name in {"stage.py","shared_restriction.py","restricted_composition.py","frame_filler.py","plan_schedule.py","freeze_candidate.py","archive_result.py","measure.py","compare_sources.py","candidate_source.py"}:
                    add("uniform-hopf/optimization-evidence/scripts/"+path.name,path.read_bytes())
            for name in ("structural-component-costs.json","structural-scheduling-estimates.json"):
                add("uniform-hopf/optimization-evidence/scheduling/"+name,Path(__file__).with_name(name).read_bytes())
            diff_dir=Path(__file__).parent/"sources/structural-comparison"
            info=json.loads((diff_dir/"proof-sources.json").read_text())
            if set(info["changed_proof_sources"])==set(changes):
                for path in sorted(diff_dir.iterdir()):
                    add("uniform-hopf/optimization-evidence/comparison/"+path.name,path.read_bytes())
            for tag in ("restriction","rank-7","mapped-filler","original-frame","original-eval8"):
                trial=Path(__file__).parent/"development"/tag
                if (trial/"receipt.json").is_file():
                    report=json.loads((trial/"receipt.json").read_text())
                    assert file_hash(trial/"compiler.log")==report["log_sha256"]
                    for name in ("receipt.json","compiler.log"):
                        add("uniform-hopf/optimization-evidence/server-components/"+tag+"/"+name,(trial/name).read_bytes())
            add("uniform-hopf/optimization-evidence/scripts/host_memory.ps1",Path(__file__).with_name("host_memory.ps1").read_bytes())
            for name in ("CONTRIBUTING.md","NAMING.md","verified.json"):
                path=Path(__file__).parent/"development/upstream"/name
                add("uniform-hopf/optimization-evidence/upstream/"+name,path.read_bytes())
            guide=Path(__file__).with_name("OPTIMIZATION.md").read_text(encoding="utf8")
            if man["build"]["parallel"].get("memory_budget_mib"):
                profile=man["build"]["parallel"]
                assert profile["workers"]==receipt["concurrency"] and profile["memory_budget_mib"]==receipt["scheduler_memory_budget_mib"]
                old="The worker limit remains three and each compiler uses one capability and an 8-GiB heap limit."
                assert guide.count(old)==1
                guide=guide.replace(old,f"The scheduler permits up to {profile['workers']} workers and reserves at most {profile['memory_budget_mib']:,} MiB across active compiler batches. Each compiler uses one capability and the original 8-GiB heap ceiling. Reservations come from earlier measured batches. The clean receipt contains the observed aggregate RSS and host pagefile sampling.")
                stable=Path(__file__).parent
                trial=stable/"comparison/verified/universal-six-a9eee25839/results"
                comp=json.loads((trial/"receipt.json").read_text())
                source=inv[comp["module"]]["source"]
                assert comp["exit_code"]==0 and comp["source_sha256"]==man["files"][source] and file_hash(trial/"compiler.log")==comp["log_sha256"]
                guide+="\n## Sixth normalized comparison\n\nThe reader constructs the complete path of normalized maps once on the universal region. It restricts that path to each subregion, including its unit history. The public local package and both coordinates remain available. [Checked proof](agda/"+source+") · [Single-module development check](optimization-evidence/server-components/universal-six/receipt.json)\n"
                for name in ("receipt.json","compiler.log"):
                    add("uniform-hopf/optimization-evidence/server-components/universal-six/"+name,(trial/name).read_bytes())
                for name in ("universal_six.py","apply_memory_schedule.py","fit_memory_profile.py","freeze_memory_candidate.py","run_memory_candidate.py"):
                    add("uniform-hopf/optimization-evidence/scripts/"+name,(stable/name).read_bytes())
                add("uniform-hopf/optimization-evidence/scheduling/fitted.json",(stable/"development/six-memory-profile.json").read_bytes())
                comparison=stable/"development/raw-unit-comparison-053d.json"
                if file_hash(p/"manifest.json")=="4a1d935b17547784fb77a399e979fcd845564ba116418162dc58291e7342c98f":
                    add("uniform-hopf/optimization-evidence/comparison/raw-and-unit.json",comparison.read_bytes())
                    add("uniform-hopf/optimization-evidence/scripts/raw_dependency_comparison.py",(stable/"raw_dependency_comparison.py").read_bytes())
                    guide+="\nThe dependency comparison follows the raw operation and the selected pole through 553 modules. All pre-existing definitions in those sources are unchanged. One shared module gained a 331-byte lemma after its former end. The reader's intermediate normalization proof now uses the universal region. Equality of the old and new higher proof terms themselves has not been established. [Source comparison](optimization-evidence/comparison/raw-and-unit.json)\n"
                activity=stable.parent/"archival/inventory/server-recovery/archival-compiler-activity.json"
                if ev.name=="memory-20261121T124144Z" and activity.is_file():
                    add("uniform-hopf/optimization-evidence/concurrent-archival-clients.json",activity.read_bytes())
                    guide+="\nDuring this laptop run a separate historical survey launched six short series of single-compiler jobs. Their durations sum to about 269 seconds. The build timings include the resulting contention. The reported peak is the process-tree sum for the delivered build. Windows memory sampling includes other processes. [Observed background activity](optimization-evidence/concurrent-archival-clients.json)\n"
            add("uniform-hopf/OPTIMIZATION.md",guide.encode("utf8"))
            add("uniform-hopf/README.md",(
                "# Synthetic Hopf fibrations in Cubical Agda\n\n"
                "The library constructs the real, complex, quaternionic and octonionic Hopf fibrations "
                "from one finite multiplication factory, including the H-space on the library’s 7-sphere. "
                "The five independent clients check the four rows and their common interface.\n\n"
                "With the pinned Agda compiler installed, change into `agda/` and run "
                "`AGDA=/path/to/pinned/agda python3 build.py`. The driver builds from source in a fresh directory.\n\n"
                "The clean laptop build took **"+format(receipt["seconds"],",.3f")+" seconds**. "
                "[Changes and build instructions](OPTIMIZATION.md) · [Endpoint producers](agda/AGDA-PRODUCERS.md) · "
                "[Source and timing comparison](optimization-evidence/optimization-audit.json) · "
                "[Full laptop receipt](optimization-evidence/receipt.json)\n").encode())
            add("uniform-hopf/PACKAGE_SHA256.json",(json.dumps(all_hashes,indent=2,sort_keys=True)+"\n").encode())
    with zipfile.ZipFile(a.output) as result:
        digest_index=json.loads(result.read("uniform-hopf/PACKAGE_SHA256.json"))
        assert {"uniform-hopf/"+f for f in digest_index}==set(result.namelist())-{"uniform-hopf/PACKAGE_SHA256.json"}
        for name,digest in digest_index.items():
            assert bytes_hash(result.read("uniform-hopf/"+name))==digest
    print(json.dumps({"artifact":str(a.output),"sha256":file_hash(a.output),"audit":audit},indent=2))


if __name__=="__main__":
    main()
