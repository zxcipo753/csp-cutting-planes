"""Reproduce the five-variable example in Section 6.

From the repository or extracted replay package root, run
python3 replay_width_example.py. You may also pass the directory
containing homogeneous_examples.py explicitly.
"""

import argparse
import sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    default_package = here if (here / "homogeneous_examples.py").is_file() else here.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, nargs="?", default=default_package)
    package = parser.parse_args().package.resolve()
    if not (package / "homogeneous_examples.py").is_file():
        parser.error(f"the package directory {package} must contain homogeneous_examples.py")
    sys.path.insert(0, str(package))
    from check_trace import replay
    from compiler import Direct
    from homogeneous_examples import HomogeneousTables

    # The signed literals below number x, y, z, u, v from 1 to 5.
    clauses = [(-1, 2), (-2, 3), (-3, -1), (1, 4), (-4, 5), (-5, 1)]
    constraints = []
    for clause in clauses:
        scope = tuple(abs(literal) - 1 for literal in clause)
        allowed = [
            values for values in product((0, 1), repeat=2)
            if any(value == (literal > 0) for value, literal in zip(values, clause))
        ]
        constraints.append((scope, allowed))
    instance = Direct([2] * 5, constraints)
    assert not instance.solutions()

    width_two = HomogeneousTables(instance, 2)
    assert (len(width_two.keys), len(width_two.removed)) == (51, 6)
    assert width_two.search() is None
    survivors = len(width_two.keys) - len(width_two.removed)
    assert survivors == 45

    width_three = HomogeneousTables(instance, 3)
    trace = width_three.search()
    assert trace is not None
    with TemporaryDirectory() as directory:
        cnf = Path(directory) / "width-example.cnf"
        instance.write(cnf)
        result = replay(cnf, trace)
    assert (result["lines"], result["actual_degree"],
            result["maximum_abs_coefficient_or_constant"]) == (141, 3, 2)
    print(f"Width 2 accepted with all {survivors} legal cells surviving.")
    print(f"Width 3 refuted the instance in {result['lines']} checked lines.")


if __name__ == "__main__":
    main()
