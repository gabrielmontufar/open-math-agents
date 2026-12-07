"""Recover and account for the exact set of compiled conic certificates."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re
import tarfile


CASES = {f"ShapeCase{number:02}" for number in range(1, 19)}
CASE_FILE = re.compile(r"(ShapeCase\d{2})[A-Za-z0-9]*\.(?:olean|ir)(?:\.[A-Za-z0-9]+)*")


def plan(groups, cache, output):
    matrix = [{"group": group["group"], "cases": group["cases"].split()} for group in groups]
    all_cases = [case for group in matrix for case in group["cases"]]
    if len(all_cases) != len(CASES) or set(all_cases) != CASES:
        raise ValueError("The full matrix must specify every certificate exactly once")

    prior_cases = set()
    artifact_ids = set()
    ids_by_origin = {}
    for origin in ("assembly", "intervals"):
        selected = []
        for artifact in cache[origin]:
            artifact_id = artifact["id"]
            cases = set(artifact["cases"])
            if type(artifact_id) is not int or artifact_id <= 0 or artifact_id in artifact_ids:
                raise ValueError(f"Invalid or repeated artifact ID: {artifact_id}")
            if not cases or cases - CASES or cases & prior_cases or len(cases) != len(artifact["cases"]):
                raise ValueError(f"Invalid or repeated certificates in artifact {artifact_id}: {sorted(cases)}")
            artifact_ids.add(artifact_id)
            prior_cases.update(cases)
            selected.append(str(artifact_id))
        ids_by_origin[origin] = ",".join(selected)

    pending = []
    for group in matrix:
        cases = [case for case in group["cases"] if case not in prior_cases]
        if cases:
            pending.append({"group": group["group"], "cases": " ".join(cases)})

    with output.open("a", encoding="utf-8") as file:
        print(f"spec={json.dumps(pending, separators=(',', ':'))}", file=file)
        print(f"group_ids={ids_by_origin['assembly']}", file=file)
        print(f"interval_ids={ids_by_origin['intervals']}", file=file)
    print(f"Recovering {len(prior_cases)} certificates. Pending compilation: {len(CASES - prior_cases)}.")


def recover(paths, destination):
    found = set()
    for path in sorted(paths):
        with tarfile.open(path, "r:gz") as archive:
            members = archive.getmembers()
            names = set()
            cases = set()
            for member in members:
                match = CASE_FILE.fullmatch(member.name)
                if not match or not member.isfile() or member.name in names or match[1] not in CASES:
                    raise ValueError(f"Unexpected case artifact member {member.name!r} in {path}")
                names.add(member.name)
                cases.add(match[1])
            if not cases or cases & found:
                raise ValueError(f"Empty or overlapping case archive {path}")
            for case in cases:
                required = {f"{case}Geometry.olean", f"{case}Combined.olean"}
                if not required <= names:
                    raise ValueError(f"Missing checked modules {sorted(required - names)} in {path}")
            archive.extractall(destination, members, filter="data")
            found.update(cases)
            print(f"Recovered {', '.join(sorted(cases))} from {path.parent.name}/{path.name}")
    if found != CASES:
        raise ValueError(f"Missing certificates: {', '.join(sorted(CASES - found))}")


def main():
    parser = ArgumentParser()
    command = parser.add_subparsers(dest="operation", required=True)
    make_plan = command.add_parser("plan")
    make_plan.add_argument("matrix")
    make_plan.add_argument("snapshot", type=Path)
    make_plan.add_argument("output", type=Path)
    extract = command.add_parser("recover")
    extract.add_argument("destination", type=Path)
    extract.add_argument("sources", type=Path, nargs="+")
    args = parser.parse_args()
    if args.operation == "plan":
        plan(json.loads(args.matrix), json.loads(args.snapshot.read_bytes()), args.output)
    else:
        recover((path for source in args.sources for path in source.rglob("*.tar.gz")), args.destination)


if __name__ == "__main__":
    main()
