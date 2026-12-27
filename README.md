# An upper bound of 328 for order 29 with a forbidden 3 by 3 submatrix

Every choice of three rows and three columns is allowed. For every binary matrix of order 29 that avoids an all-one submatrix of this size, the number of ones is at most 328.

| Order | Bound | Statement and proof | Theorem | Modules |
|---:|---:|---|---|---:|
|29|328|[Result29U328.lean](Result29U328.lean)|square29Upper328|19117|

## Reproduce a proof

Use a fresh checkout at the indicated commit with elan, Git, Python 3.10 or later and a 64-bit machine. Lean is pinned to 4.31.0 and the Mathlib commit is fabf563a7c95a166b8d7b6efca11c8b4dc9d911f. Downloading dependencies requires network access. The proof is self-contained once these dependencies are in place.

    python3 replay.py --audit-only
    bash check.sh 29

The project has 19,117 proof modules including the final statement. Modules are compiled serially to limit peak memory. The numerical checks are substantial and can take many hours. In a checkout where Lake has already installed the pinned dependencies, the second command can be replaced by

    lake env python3 validate.py 29

The default check compiles the selected proofs from source, checks the final axiom reports, builds the independent statement module and runs the direct comparison in CheckBound.lean. The comparison uses the kernel's definitional equality test on the statement constant applied to the three numeric parameters. It also walks the constants used by the result, allowing only propositional extensionality, classical choice and quotient soundness. Each certificate contains an unfolded matrix statement. Its type is checked against LeapsInBounds.Zarankiewicz.UpperBound.

For an additional replay of declarations from compiled files into an environment initialized only with the stated library imports and the reference definitions, use

    bash check.sh --full 29

This second pass uses Lean's own replay implementation. It is a further check with the same kernel. It can substantially increase the time and memory required. If a run is interrupted, use --resume for a trusted local build in this checkout. Resume mode checks the build version and the hashes of prior object and log files. Avoid accepting object files from other machines. A new checkout with a clean build is preferable for independent review.

## Files and scope

The statement module is from [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/5705b6064b79afe13fadfd4d42644fa4b15b2637/formal/LeapsInBounds/Statements/Zarankiewicz.lean). Its original MIT notice is in LICENSE-Leaps. It is compiled here using the version of Lean pinned by this project. Verification records from the local direct checks appear in records/compare*.txt, and the source-build axiom reports appear in records/result*.txt. A records/kernel*.txt file is included only when the additional full replay completed. These are local checks, separate from the repository maintainer's own verification.

The argument projects other lines onto a marked neighborhood. The projected blocks intersect pairwise in at most two points. Counting the projected weights in both orientations gives a total budget. Certificates cover critical families up to explicit relabeling and bound the weights of columns outside the neighborhood. Each leaves a finite checking problem in Lean. The proof sources contain the data for the finite tests. No external optimizer or graph library participates in the kernel checks.

The project extends [the earlier upper-bound certificates](https://github.com/daniel-munro/leaps-in-bounds/pull/757), previously [checked by the host repository](https://github.com/daniel-munro/leaps-in-bounds/pull/758). Related methods include J. Davies's [marked projection and completion searches](https://github.com/jasondavies/zarankiewicz-numbers/blob/7c38abbb38916daac5fc681665ef39b7759e0b0e/paper/zarankiewicz-numbers.tex) and [pinetail-a's projection search](https://github.com/pinetail-a/zarankiewicz/blob/8653c4cb13d0184064ce9a36221318ba74adc21f/scripts/prove_z24x25_ub.cpp).

Cognition Devin assisted with candidate bounds and projection data. OpenAI Codex developed and refined mathematical arguments, produced the formalization and finite certificates, and ran the local checks. The submitting account is Aze-Sh. No claim of external peer review is made.

## The critical projections

This project strengthens the bound at order 29 in [PR 902](https://github.com/daniel-munro/leaps-in-bounds/pull/902). The proof of the earlier 329 bound remains available in that submission.

Suppose 329 entries are one, deleting extras if necessary. Project the other 28 parallel lines onto the neighbourhood of each line. The projected blocks meet pairwise in at most two points. The proof classifies the critical projections and rules them out by bounding the total size of the outside columns. The main eleven-point case has projected weight 116. It comprises 3,369 ordinary representatives and one exceptional representative. A separate argument treats degree ten, transferring the shortfall to a degree-thirteen neighbour. Summing the resulting inequalities over both orientations yields a contradiction. No result for order 28 is needed.

The entry point Result29U328.lean states the unconditional bound for arbitrary Boolean matrices. Strong328.lean supplies the contrapositive. The project files are self-contained and should be built in their own directory.

## Negative control

The comparison was repeated with the right-hand side deliberately changed from 328 to 327. The expected mismatch is recorded in records/negative29.txt. This tests whether the checker distinguishes adjacent bounds. It does not decide whether the stronger inequality is true. After a successful build the control can be repeated with

    lake env bash -c 'LEAN_PATH="build:$LEAN_PATH" lean -j1 -s131072 --run CheckBound.lean 29 327 square29Upper328 order29.txt quick'
