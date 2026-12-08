#!/usr/bin/env python3
"""Extract the exact definitions needed for the radius-model bridge."""

import sys
import tarfile
from pathlib import Path


def declaration(source: str, name: str) -> str:
    start = source.index(f"\ndef {name} ") + 1
    return source[start:].split("\n\n", 1)[0]


def main() -> None:
    problem_path, triplewise_path, plane_path, archive_path, output_path = map(
        Path, sys.argv[1:]
    )
    problem = problem_path.read_text(encoding="utf-8")
    triplewise = triplewise_path.read_text(encoding="utf-8")
    plane = plane_path.read_text(encoding="utf-8")
    triplewise_start = triplewise.index("\nprotected def Triplewise ") + 1
    triplewise_def = triplewise[triplewise_start:].split("\n\n", 1)[0]
    metric = [
        "import Mathlib",
        "open scoped Classical",
        'local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)',
        "namespace Set",
        "variable {α : Type*}",
        triplewise_def,
        "end Set",
        "namespace EuclideanGeometry",
        "section",
        "variable {V P : Type*}",
        "variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]"
        " [NormedAddTorsor V P]",
        declaration(plane, "NonTrilinear"),
        "end",
        declaration(plane, "NoFourConcyclic"),
        declaration(plane, "InGeneralPosition"),
        "end EuclideanGeometry",
        "namespace Erdos827",
        declaration(problem, "OnCircleOfRadius"),
        declaration(problem, "HasDistinctCircumradii"),
        "end Erdos827",
    ]
    (output_path / "RadiusProblemDefinitions.lean").write_text(
        "\n\n".join(metric) + "\n", encoding="utf-8"
    )
    with tarfile.open(archive_path, "r:gz") as archive:
        root = "principia/Principia/DistinctCircumradii/"
        basic = archive.extractfile(root + "Basic.lean").read().decode("utf-8")
        statement = archive.extractfile(root + "Census/Statement.lean").read().decode("utf-8")
        seven = archive.extractfile(root + "SevenPoints.lean").read().decode("utf-8")
    start = basic.index("namespace DistinctCircumradii")
    end = basic.index("\ntheorem ne_of_gp", start)
    coordinate = [
        "import Mathlib",
        basic[start:end].rstrip(),
        declaration(statement, "OctahedralSix"),
        declaration(seven, "refl2"),
        declaration(seven, "CentralSix"),
        "end DistinctCircumradii",
    ]
    (output_path / "RadiusPrincipiaDefinitions.lean").write_text(
        "\n\n".join(coordinate) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
