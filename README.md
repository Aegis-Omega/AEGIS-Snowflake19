# AEGIS Ω · Snowflake 19

**Erasure Geometry and Quantum Recovery in the Snowflake 19 Walsh Frame**

A 64-by-19 real Walsh frame connects a prime-weighted encoding, scalar interpolation and recovery of density matrices with a finite reference. The manuscript is in [paper/snowflake19.tex](paper/snowflake19.tex). The formal targets are listed in [comparator.json](comparator.json).

## A concrete distinction

Retain sensors `0,18,27,23,30,2,11,37,44,53,60,32,41,49,56,5,12,38,47,16`. Their scalar frame has rank 19. At contrast 1/3 the second channel has 16 strictly positive profile columns spanning a 15-dimensional space. Every state of rank at most four is identifiable even against an unrestricted competitor. Two rank-five states give the same raw and conditional readings. The contrast 683/2048 restores full injectivity on every separating mask. The paper explains why an exact inverse at this nearby setting can amplify entrywise errors by more than 137,182.

## Mathematical scope

* `prime_snowflake` uses a common prime set. The laws may depend on the state, the deletion and the calibration. Prime losses of up to 49% refer to the full arithmetic window. Sensor masks are a separate operation.
* `profile_iff` concerns all homogeneous diagonal mixers. The sharp threshold 21 for that test is specific to this quantifier.
* `joint_profiles` reduces the linear obstruction to at most 19 columns. `physical_tests` distinguishes raw, conditional and flagged experiments.
* `signed_rank_test` handles asymmetric rank restrictions, with a trace row required for the raw experiment without a reference. A bound of 19 disables the corresponding restriction on a joint state. `prime_rank_transfer` realizes the criterion with state laws fixed before choosing the mask, contrast or ranks.
* The observation includes surviving coherences. Recovering an arbitrary state from sensor populations alone is outside these statements.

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

