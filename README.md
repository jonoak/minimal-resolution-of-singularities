# minimal-resolution-of-singularities

A Lean 4 proof of Hironaka's Resolution of Singularities in characteristic zero, as a standalone package: 498 files, 150,140 lines, with Mathlib as the only external import.

**Video walkthrough (21 min):** [We Opened the 18-Million-Line Riemann Hypothesis Proof](https://youtu.be/dQ7SHth0qjs) on Folded Vector.

Extracted from `constantterm/gln`, commit `9924a353b78b2920c20fdf585ae0e302d6206451`. Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Headline theorems

In `AlgebraicGeometry/Resolution/MainTheorem.lean`:

```lean
theorem strongResolutionOfSingularitiesCharZeroRelDim_holds :
    StrongResolutionOfSingularitiesCharZeroRelDim.{u}

theorem weakResolutionOfSingularitiesCharZero_holds :
    WeakResolutionOfSingularitiesCharZero.{u}
```

The statements are in `AlgebraicGeometry/Resolution/Statement.lean`:

- **Weak:** for a reduced, quasi-compact scheme `X`, locally of finite type over a field of characteristic 0, there is a proper `π : Y ⟶ X` with `Y` smooth over the field, such that `π` is an isomorphism over the smooth locus and the preimage of the smooth locus is dense.
- **Strong (RelDim):** there is a resolution rule satisfying the above, with centers over the singular locus and an snc condition on the reduced preimage of the singular locus, functorial for smooth morphisms of constant relative dimension and for field extensions.

## Read before citing

1. **Functoriality is restricted.** It is proved only for smooth morphisms of a constant relative dimension `r`, plus field extensions. The version for all smooth morphisms (`StrongResolutionOfSingularitiesCharZero`, `Statement/Unrestricted.lean`) is only defined. That file proves it implies the RelDim version, and nothing in the source repository proves it.
2. **Blow-up centers are not stated to be smooth.** `BlowupSeq` does not require smooth or regular centers; they are arbitrary ideal sheaves lying over the singular locus. This is normal for non-embedded functorial resolution, but it is weaker than "a sequence of blow-ups in smooth centers".
3. **Proper, not projective.** The statement says `IsProper`.
4. **snc scope.** The snc condition (`ResolutionDef8`) applies to the reduced preimage of the singular locus and is checked with a regular system of parameters at each point.

## Quick start

```bash
lake exe cache get && lake build VerifySlice
```

The Lean version is pinned in `lean-toolchain` (Lean 4.34.1) and dependencies in `lake-manifest.json`.

## Axioms

Verbatim `#print axioms` output:

```
'Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Hironaka.weakResolutionOfSingularitiesCharZero_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Independent kernel check (Rust `nanoda`)

Verbatim lines from `summary_slices.txt`:

```
export-Resolution exit:0 0:32.50 7614652  bytes:780563377
nanoda-Resolution exit:0 0:13.23 1348908  | Checked 70709 declarations with no errors 
```

The printed theorems and axioms are in [docs/AUDIT.md](docs/AUDIT.md).

## Build cost

| Measure | Value |
|---|---|
| Wall time | 9:24.33 (9m 24s) |
| Peak RSS, largest single process | 7,368,696 kB (7.03 GiB) |
| CPU time, user + sys | 2,070 + 496 s |
| Repo files compiled from source | 498 |
| Lake jobs | 9,423 |
| Exit | 0 |

Conditions of this measurement:

- Host: AMD MI300X cloud host, 20 cores, 235 GiB RAM, CPU only. Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`).
- Mathlib `.lake/packages` was copied from a prebuilt repository, so the time **excludes** downloading or compiling Mathlib.
- Sibling builds were running on the same machine, so the wall time is pessimistic.

## Layout

Files and lines under `AlgebraicGeometry/Resolution`:

| Directory | Files | Lines |
|---|---:|---:|
| Principalization | 219 | 71,863 |
| Coordinates | 45 | 17,027 |
| Descent | 71 | 15,193 |
| Derivations | 38 | 10,682 |
| Resolution | 28 | 8,377 |
| Charts | 21 | 6,652 |
| Blowup | 25 | 6,615 |
| MaximalContact | 18 | 5,456 |
| Isolation | 10 | 4,406 |
| ForMathlib | 20 | 3,564 |
| Root and Statement | 3 | 305 |

Import closure of `AlgebraicGeometry.Resolution.MainTheorem`: DAG height 35, max distance 9, 1 external import (Mathlib). `VerifySlice.lean` is not counted. The closure was computed with `scripts/extract_closure.py`.

## Companion repositories

- [minimal-riemann-hypothesis](https://github.com/jonoak/minimal-riemann-hypothesis) - 586/649-file RH & Hecke GRH core, downstream GRH proofs, interactive dependency explorer, and MI300X GPU compute lab
- [minimal-abc-conjecture](https://github.com/jonoak/minimal-abc-conjecture) - standalone ABC slice + `abc_textbook` bridge + 16 Rust-`nanoda`-verified unconditional theorems
