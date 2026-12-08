from pathlib import Path
from sys import argv
import re


def clauses_for_progressions(size, length, sign):
    for step in range(1, (size - 1) // (length - 1) + 1):
        for first in range(1, size - (length - 1) * step + 1):
            yield tuple(sign * (first + i * step) for i in range(length))


def satisfies(word, clause):
    return any(bool(word & (1 << (abs(literal) - 1))) == (literal > 0) for literal in clause)


def main():
    lean_file, output = map(Path, argv[1:])
    text = lean_file.read_text(encoding="utf-8")
    match = re.search(r"^def coloringWords113 : List ℕ := \[([0-9,\s]+)^\]$", text, re.MULTILINE)
    if not match:
        raise ValueError("Could not find the literal color-word list in the Lean file")

    words = [int(field) for field in match[1].split(",")]
    size = 113
    if len(words) != 30 or len(set(words)) != 30 or any(w < 0 or w >= 2**size for w in words):
        raise ValueError("Expected 30 distinct 113-bit words")

    clauses = [
        *clauses_for_progressions(size, 3, -1),
        *clauses_for_progressions(size, 11, 1),
    ]
    if len(clauses) != 3719:
        raise ValueError("Incorrect number of progression clauses")
    for word in words:
        if not all(satisfies(word, clause) for clause in clauses):
            raise ValueError(f"Invalid coloring word: {word}")

    blocks = [
        tuple(-i if word & (1 << (i - 1)) else i for i in range(1, size + 1))
        for word in words
    ]
    formula = clauses + blocks
    with output.open("w", encoding="ascii", newline="\n") as writer:
        writer.write(f"p cnf {size} {len(formula)}\n")
        for clause in formula:
            writer.write(" ".join(map(str, clause)) + " 0\n")
    print(f"Generated {len(clauses)} progression clauses and {len(blocks)} blockers from the Lean file.")


if __name__ == "__main__":
    main()
