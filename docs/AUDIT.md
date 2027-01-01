# Audit: Resolution of Singularities

Source: `constantterm/gln`, commit `9924a353b78b2920c20fdf585ae0e302d6206451`.

## 1. Static escape-hatch scan (`scripts/audit_escapes.py`)

| Closure | Files scanned | Lines | Forbidden hits | Result |
|---|---:|---:|---:|---|
| resolution | 499 (498 + VerifySlice) | 150,146 | 0 | PASS |

Checked: `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `skipKernelTC`, `addDeclWithoutChecking`, `run_cmd`, `elab`, `elab_rules`.

This is a textual scan. It complements, and does not replace, the kernel evidence below.

## 2. `#print axioms` (Lean build)

```
'Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Hironaka.weakResolutionOfSingularitiesCharZero_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 3. Independent kernel check (Rust `nanoda`)

The following is verbatim from `summary_slices.txt`:

```
export-Resolution exit:0 0:32.50 7614652  bytes:780563377
nanoda-Resolution exit:0 0:13.23 1348908  | Checked 70709 declarations with no errors 
```

```
theorem Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds.{u} :
  Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim :=
  _

theorem Hironaka.weakResolutionOfSingularitiesCharZero_holds.{u} : Hironaka.WeakResolutionOfSingularitiesCharZero := _

axiom propext {a b : Prop} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 70709 declarations with no errors
```

## 4. Statement review

Statements, from `AlgebraicGeometry/Resolution/Statement.lean`:

```lean
def StrongResolutionOfSingularitiesCharZeroRelDim : Prop :=
  ∃ R : ResolutionRule.{u},
    IsResolutionRule R ∧ IsSmoothOfRelDimFunctorial R ∧ IsFieldFunctorial R

def WeakResolutionOfSingularitiesCharZero : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

def IsResolutionRule (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).topMap ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).topMap ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).topMap f.smoothLocus) ∧
    Dense ((R k X f).topMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).CentersOver ((singularLocus f : TopologicalSpace.Closeds X) : Set X) ∧
    ResolutionDef8 (reducedPreimage (R k X f).topMap (singularLocus f))
```

**Verdict: genuine and non-vacuous.** It uses Mathlib `Scheme`, `Smooth`, `IsProper`, `IsRegularLocalRing`; blow-ups are defined by the usual universal property (`IsBlowup`); the hypotheses (reduced, finite type, characteristic 0) are plainly satisfiable and the conclusions (smooth, proper, isomorphism over the smooth locus, dense preimage) cannot be met trivially for a singular `X`.

## 5. Caveats against the textbook wording

1. Functoriality is proved only for smooth morphisms of a constant relative dimension `r` (plus field extensions). The version for all smooth morphisms (`StrongResolutionOfSingularitiesCharZero`, `Statement/Unrestricted.lean`) is only defined; that file proves it implies the RelDim version, and nothing in the source repository proves it.
2. `BlowupSeq` does not require the centers to be smooth or regular; they are arbitrary ideal sheaves lying over the singular locus. This is normal for non-embedded functorial resolution, but it is weaker than "a sequence of blow-ups in smooth centers".
3. The statement says `IsProper`, not projective.
4. The snc condition (`ResolutionDef8`) applies to the reduced preimage of the singular locus and is checked with a regular system of parameters at each point.

## 6. Scope of this evidence

The checks above show that the stated theorems type-check and which axioms they use. The statement review is about faithfulness of the statements; no line-by-line mathematical review of the proof is reported.
