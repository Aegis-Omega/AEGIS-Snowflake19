# AEGIS Ω · Snowflake 19

**Erasure Geometry and Quantum Recovery in the Snowflake 19 Walsh Frame**

A 64-by-19 real Walsh frame connects a prime-weighted encoding, scalar interpolation and recovery of density matrices with a finite reference. The manuscript is in [paper/snowflake19.tex](paper/snowflake19.tex). The formal targets are listed in [comparator.json](comparator.json).

## Main results

For either channel at every contrast in (0,1], through 25 sensor erasures a physical collision occurs exactly when the remaining scalar frame has rank below 19. On a separating mask the linear recovery theorem works with any finite reference system. The cutoff 25 is sufficient. The first failure outside this range is not determined here.

For k ≤ 23, the number of failing masks is

    284 choose(48, 64−k) + 912 choose(44, 64−k).

The two coefficients count minimal obstructions of sizes 16 and 20. They give 20,922,734,976 failures at k = 23. At k = 24 some masks contain multiple minimal obstructions, so adding the counts of supersets can overcount them. The first four generalized support minima are 16, 24, 28 and 30.

The finite computation in sections 05D and 05E extends the count to k = 24 and 25. Add the term `3000 choose(40, 64−k)` to the preceding expression. The total is **107,290,922,208** at 24 and **477,288,845,056** at 25. The signed correction is 9,440 additional minimal masks minus 6,440 excess incidences. The computation is supplied separately from the 13 Lean targets.

**Explore the proof.** Download [snowflake19.html](supplement/snowflake19.html) and open it locally in a browser with BigInt support. The labels are in Bosnian. The page computes the ranks in integer arithmetic, including the trace row for unconditioned states without a reference, and compares the two fixed rank-five states at your settings. It works offline. Choose *Rezonanca* to start with the example below.

## A concrete distinction

Retain sensors `0,18,27,23,30,2,11,37,44,53,60,32,41,49,56,5,12,38,47,16`. Their scalar frame has rank 19. At contrast 1/3 the second channel has 16 strictly positive profile columns spanning a 15-dimensional space. Every state of rank at most four is identifiable even against an unrestricted competitor. Two rank-five states give the same raw and conditional readings. The contrast 683/2048 restores full injectivity on every separating mask. The paper explains why an exact inverse at this nearby setting can amplify entrywise errors by more than 137,182.

## Mathematical scope

* `prime_snowflake` uses a common prime set. The laws may depend on the state, the deletion and the calibration. Prime losses of up to 49% refer to the full arithmetic window. Sensor masks are a separate operation.
* `profile_iff` concerns all homogeneous diagonal mixers. The sharp threshold 21 for that test is specific to this quantifier.
* §05A–05C and §08A–08C in the manuscript give the geometric and spectral arguments behind `support_hierarchy`, `small_erasures` and `physical_spectrum`.
* `joint_profiles` reduces the linear obstruction to at most 19 columns. `physical_tests` distinguishes raw, conditional and flagged experiments.
* `signed_rank_test` handles asymmetric rank restrictions, with a trace row required for the raw experiment without a reference. A bound of 19 disables the corresponding restriction on a joint state. `prime_rank_transfer` realizes the criterion with state laws fixed before choosing the mask, contrast or ranks.
* The observation includes surviving coherences. Recovering an arbitrary state from sensor populations alone is outside these statements.

## Finite supplement

The first 1,196 entries in [masks.tsv](supplement/masks.tsv) and the 9,440 further entries in [extra24.hex](supplement/extra24.hex) use bit s for erased sensor s. The scripts use Python 3.10 or later and the standard library.

    python3 -I supplement/supports.py --catalogue /tmp/snowflake-masks.tsv
    cmp supplement/masks.tsv /tmp/snowflake-masks.tsv
    python3 -I supplement/tail25.py --catalogue /tmp/snowflake-extra24.hex
    cmp supplement/extra24.hex /tmp/snowflake-extra24.hex
    python3 -I supplement/resonance.py

The count at 24 and 25 uses reduction modulo 3 as a necessary test, followed by exact rational rank tests on representatives of every symmetry orbit. It includes the 1,440 minimal 24-sets whose primitive vector reduces to weight 22. A direct C++20 enumeration provides an optional cross-check on every small support in the ternary search. For that choice, run the following **in place of** the tail25.py command above.

    c++ -O3 -std=c++20 supplement/direct.cpp -o /tmp/snowflake-direct
    /tmp/snowflake-direct > /tmp/snowflake-ternary.txt
    python3 -I supplement/tail25.py --direct /tmp/snowflake-ternary.txt --catalogue /tmp/snowflake-extra24.hex

The catalogue and exact polynomial calculations are independent cross-checks. Lean does not read their output. To typeset the paper, run XeLaTeX twice from the paper directory with Noto Serif, Noto Sans, DejaVu Sans Mono and Latin Modern Math installed.

## Verification from source

Use the pinned Lean toolchain and mathlib commit in this directory. In a clean checkout with the dependencies available, run

```sh
lake build Solution
lake build Challenge
lake env leanchecker Solution
python3 -I supplement/resonance.py
```

With a compatible Lean Comparator and its pinned exporter installed, use

```sh
lake comparator --json --config comparator.json
```

The [challenge](Challenge.lean) intentionally reserves one proof hole per statement. Its separate definition modules live in [SnowflakeStatement](SnowflakeStatement). The [solution](Solution.lean) builds independently and contains proof terms. The targets have the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The accompanying evidence describes the local checks using previously verified inputs, closed proof exports and the independent checkers. The commands above describe reproduction from sources.

## Credits

The source ledger is [provenance/MODULES.tsv](provenance/MODULES.tsv). See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE), [LICENSE](LICENSE) and [provenance/Prime-Walsh.yaml](provenance/Prime-Walsh.yaml) for origins, changes and assistance. The polynomial gcd in the resonance supplement is a separate exact computation. No external submission or human review is asserted.

