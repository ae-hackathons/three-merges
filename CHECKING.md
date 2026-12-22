# How to check Three Merges

## Lean

The project uses Lean v4.35.0 and Mathlib v4.35.0. Install Lean through elan, then open the extracted project folder and run the following commands. The first downloads Mathlib dependencies.

    lake exe cache get
    ./verify.sh

The script builds all modules and prints the definitions, theorem statements and axiom dependencies in Audit.lean. You can also use lake build ThreeMerges and lake env lean Audit.lean directly. The warnings suggesting Lean module syntax do not affect kernel checking. The build uses ordinary imports so the replay tool can inspect the proof bodies.

- BPE.greedy_three proves the theorem for arbitrary strings in original gap coordinates. Row names are natural numbers. Choice.best compares the actual number of replaced pairs against every single-type disjoint pack. A partial step with fixed operands satisfies Tile by reading their spellings at each occurrence. This allows the comparator more freedom than a trainer with distinct token IDs. See Model.lean for the exact assumptions.
- BPE.seven_twelfths proves the same bound under weaker local constraints.
- BPE.Example.sharp scans the example string from left to right. The first two numbers in each triple give the saving and the maximum score over all current adjacent pairs. The Boolean confirms that the new character is fresh. Lean reduces these computations with decide +kernel.

The interpretation of a normal tokenizer run as a gap trace is in the paper. There is no formal equivalence proof between a production tokenizer and the gap model. The numerical example uses a separate list implementation.

## Local kernel replay

The optional replay uses the [Indago checker](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean). Download Check.lean at that revision and run the command below after the build.

    python3 replay.py /path/to/Check.lean replay-local.json

The script starts a separate Lean process with only dependencies on its search path, then supplies the eight compiled project modules. The archived replay in verification/kernel.json lists 63 theorem declarations, including structure projections. It recorded no kernel errors or rejected modules. The three standard axioms are propext, Classical.choice and Quot.sound. A local replay is a check of the compiled proofs, not external review.

## Optional independent tests

In the full project, use Python 3.10 or later and Node.js 18 or later. No additional packages are needed.

    python3 tests/smoke.py
    node tests/demo.cjs

The four numeric columns followed by a fraction in verification/smoke.txt give alphabet size, maximum length, word count, greedy paths and smallest ratio. The search enumerates partial choices and all legal greedy tie choices on binary lengths 2–11 and ternary lengths 2–8. The example tests check both traces in the paper and reconstruction of the text.

## Rebuild the paper

Run pdflatex twice on paper/three-merges.tex. The PDF has no external asset dependencies.
