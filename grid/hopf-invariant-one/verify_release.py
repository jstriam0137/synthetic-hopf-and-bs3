"""Verify the shipped source and recorded replay data using Python's standard library."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence" / "clean"
ENDPOINT = "HopfInvariantOne.Continuation.SphericalHopfInvariantOne"
CLIENT = "SphericalDimensionClient"


def read(path):
    return json.loads(path.read_bytes())


def check_hash(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise ValueError(f"Digest mismatch: {path.name}")


def graph_modules(name):
    graph = (EVIDENCE / (name + ".dot")).read_text(encoding="utf-8")
    return set(re.findall(r'\[label="([^"]+)"\]', graph))


def main():
    receipt = read(EVIDENCE / "receipt.json")
    if receipt["status"] != "verified" or not receipt["started_compilation"]:
        raise ValueError("Missing complete replay")
    if receipt["under_7200_seconds"] != (receipt["seconds"] < 7200):
        raise ValueError("Inconsistent performance result")

    for name, hashes in read(ROOT / "evidence" / "PUBLIC-DIGEST-MAP.json").items():
        check_hash(EVIDENCE / name, hashes["published_sha256"])
    for filename, key in [
        ("plan.json", "plan_sha256"),
        ("sources.json", "source_manifest_sha256"),
        ("verified-foundations.json", "foundations_sha256"),
        ("endpoint-closure.json", "endpoint_closure_sha256"),
        ("resources.csv", "resources_sha256"),
    ]:
        check_hash(EVIDENCE / filename, receipt[key])

    manifest = read(EVIDENCE / "verified-foundations.json")
    endpoint = read(EVIDENCE / "endpoint-closure.json")
    summary = read(EVIDENCE / "verified-audit-summary.json")
    if (set(manifest) != graph_modules(CLIENT) or set(endpoint) != graph_modules(ENDPOINT)
            or len(manifest) != receipt["actual_client_modules"]
            or len(endpoint) != receipt["actual_endpoint_modules"]
            or set(endpoint) - set(manifest) or summary["source_review_required"]):
        raise ValueError("Source closure or audit mismatch")
    for filename, properties in summary["libraries"].items():
        check_hash(ROOT / filename, properties["sha256"])

    for name, info in manifest.items():
        folder = "compiler-primitives" if info["layer"] == "compiler" else info["layer"]
        stem = ROOT / folder / Path(*name.split("."))
        matches = [p for ext in (".agda", ".lagda.md") if (p := stem.with_suffix(ext)).is_file()]
        if len(matches) != 1:
            raise ValueError(f"Missing or ambiguous source for {name}")
        check_hash(matches[0], info["sha256"])

    stages = receipt["runs"]
    if [r["module"] for r in stages] != [p["module"] for p in read(EVIDENCE / "plan.json")]:
        raise ValueError("Stage list mismatch")
    for stage in stages:
        name = stage["module"]
        check_hash(EVIDENCE / (name + ".log"), stage["log_sha256"])
        check_hash(EVIDENCE / (name + ".dot"), stage["graph_sha256"])
        if (stage["exit_code"] != 0 or stage["closure_size"] != len(graph_modules(name))
                or stage["source_sha256"] != manifest[name]["sha256"]):
            raise ValueError(f"Stage mismatch: {name}")
    print(f"Verified {len(manifest)} source modules and {len(stages)} stage records.")
    print("Source layers:", dict(Counter(row["layer"] for row in manifest.values())))
    print(f"Recorded wall time {receipt['seconds']:.3f} s; under 7200 s: {receipt['under_7200_seconds']}.")


if __name__ == "__main__":
    main()
