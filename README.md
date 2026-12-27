# Square binary matrices avoiding a full three by three submatrix

Every choice of three rows and three columns is allowed. The upper bounds here apply to arbitrary binary matrices. The values remain upper bounds until a construction of the same weight is known. Each theorem has the form “For every matrix, if it avoids the specified pattern then its weight is at most k.”

| Order | Bound | Statement and proof | Theorem | Modules |
|---:|---:|---|---|---:|
|27|293|[Result27U293.lean](Result27U293.lean)|square27Upper293|1589|
|28|311|[Result28U311.lean](Result28U311.lean)|square28Upper311|277|
|29|329|[Result29U329.lean](Result29U329.lean)|square29Upper329|700|
|30|347|[Result30U347.lean](Result30U347.lean)|square30Upper347|1115|

## Reproduce a proof

Use a fresh checkout at the indicated commit with elan, Git, Python 3.10 or later and a 64-bit machine. Lean is pinned to 4.31.0 and the Mathlib commit is fabf563a7c95a166b8d7b6efca11c8b4dc9d911f. Downloading dependencies requires network access. The proof is self-contained once these dependencies are in place.

    python3 replay.py --audit-only
    bash check.sh 27

To check all included statements in one build, use

    bash check.sh 27 28 29 30

There are 3080 distinct proof modules across these orders. Modules are compiled serially to limit peak memory. The numerical checks are substantial and can take many hours. In a checkout where Lake has already installed the pinned dependencies, the second command can be replaced by

    lake env python3 validate.py 27

The default check compiles the selected proofs from source, checks the final axiom reports, builds the independent statement module and runs the direct comparison in CheckBound.lean. The comparison uses the kernel's definitional equality test on the statement constant applied to the three numeric parameters. It also walks the constants used by the result, allowing only propositional extensionality, classical choice and quotient soundness. Each certificate contains an unfolded matrix statement. Its type is checked against LeapsInBounds.Zarankiewicz.UpperBound.

For an additional replay of declarations from compiled files into an environment initialized only with the stated library imports and the reference definitions, use

    bash check.sh --full 27

This second pass uses Lean's own replay implementation. It is a further check with the same kernel. It can substantially increase the time and memory required. If a run is interrupted, use --resume for a trusted local build in this checkout. Resume mode checks the build version and the hashes of prior object and log files. Avoid accepting object files from other machines. A new checkout with a clean build is preferable for independent review.

## Files and scope

The statement module is from [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/5705b6064b79afe13fadfd4d42644fa4b15b2637/formal/LeapsInBounds/Statements/Zarankiewicz.lean). Its original MIT notice is in LICENSE-Leaps. It is compiled here using the version of Lean pinned by this project. Verification records from the local direct checks appear in records/compare*.txt, and the source-build axiom reports appear in records/result*.txt. A records/kernel*.txt file is included only when the additional full replay completed. These are local checks, separate from the repository maintainer's own verification.

The argument projects other lines onto a marked neighborhood. The projected blocks intersect pairwise in at most two points. Counting the projected weights in both orientations gives a total budget. Certificates cover critical families up to explicit relabeling and bound the weights of columns outside the neighborhood. Each leaves a finite checking problem in Lean. The proof sources contain the data for the finite tests. No external optimizer or graph library participates in the kernel checks.

The project extends [the earlier upper-bound certificates](https://github.com/daniel-munro/leaps-in-bounds/pull/757), previously [checked by the host repository](https://github.com/daniel-munro/leaps-in-bounds/pull/758). Related methods include J. Davies's [marked projection and completion searches](https://github.com/jasondavies/zarankiewicz-numbers/blob/7c38abbb38916daac5fc681665ef39b7759e0b0e/paper/zarankiewicz-numbers.tex) and [pinetail-a's projection search](https://github.com/pinetail-a/zarankiewicz/blob/8653c4cb13d0184064ce9a36221318ba74adc21f/scripts/prove_z24x25_ub.cpp).

Cognition Devin assisted with candidate bounds and projection data. OpenAI Codex developed and refined mathematical arguments, produced the formalization and finite certificates, and ran the local checks. The submitting account is Aze-Sh. No claim of external peer review is made.
