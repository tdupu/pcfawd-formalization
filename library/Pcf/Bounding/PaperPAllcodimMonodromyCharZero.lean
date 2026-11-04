/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Bounding.AllCentrePointClosureMonodromy
public import Pcf.Bounding.AllSubvarietyCharZeroSeparable
public import Pcf.Bounding.PaperPMonodromyDefinition

/-!
# Monodromy at every centre in characteristic zero

`paper-p.tex`, Lemma `lem:allcodim-monodromy`: for `u : Y → X` finite surjective
with monodromy not divisible by `p`, every integral closed `W ⊆ Y` with
`V = u(W)` gives a separable extension `k(W)/k(V)` whose Galois closure has degree
not divisible by `p`.  For `p = 0` the divisibility clause is vacuous
(`IsPaperPMonodromyNotDivisibleBy 0 _` holds by definition; the certificate
predicate `IsPrimeToPMonodromyMap 0` would instead force degree one, since
`Nat.Coprime n 0 ↔ n = 1`, so it is not used here), and the content is the
separability of `k(W)/k(V)`, which holds in characteristic zero without any
hypothesis on `u`.
-/

@[expose] public section

namespace Pcf

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

set_option linter.style.haveILetI false

/-- A finite dominant map of integral schemes whose target has characteristic-zero
generic stalk induces a separable extension of generic stalk fields. -/
theorem isGenericallySeparableSchemeMap_of_charZero
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    [IsIntegral X] [IsIntegral Y]
    [CharZero (Y.presheaf.stalk (genericPoint Y))] :
    IsGenericallySeparableSchemeMap f := by
  have hgp : f (genericPoint X) = genericPoint Y :=
    map_genericPoint_eq_of_isDominant f
  let e := (Y.presheaf.stalkCongr (Inseparable.of_eq hgp)).commRingCatIsoToRingEquiv
  have hfield : IsField (Y.presheaf.stalk (f (genericPoint X))) :=
    e.toMulEquiv.isField (Field.toIsField _)
  letI : Field (Y.presheaf.stalk (f (genericPoint X))) := hfield.toField
  letI : CharZero (Y.presheaf.stalk (f (genericPoint X))) :=
    charZero_of_injective_ringHom e.symm.injective
  letI := (f.stalkMap (genericPoint X)).hom.toAlgebra
  letI : FaithfulSMul (Y.presheaf.stalk (f (genericPoint X)))
      (X.presheaf.stalk (genericPoint X)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (f.stalkMap (genericPoint X)).hom.injective
  letI : Algebra.QuasiFinite (Y.presheaf.stalk (f (genericPoint X)))
      (X.presheaf.stalk (genericPoint X)) := f.quasiFiniteAt (genericPoint X)
  letI : Module.Finite (Y.presheaf.stalk (f (genericPoint X)))
      (X.presheaf.stalk (genericPoint X)) :=
    Algebra.QuasiFinite.iff_of_isArtinianRing.mp inferInstance
  letI : PerfectField (Y.presheaf.stalk (f (genericPoint X))) := PerfectField.ofCharZero
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- **Monodromy at every centre, characteristic zero.**  Let `f : X ⟶ Y` be finite and
dominant between integral schemes, `Y` over a characteristic-zero field
`k`.  For every point `x`, the extension of function fields of the reduced closures
`k(closure x) / k(closure (f x))` is separable, and the monodromy condition "not divisible
by `0`" (`IsPaperPMonodromyNotDivisibleBy 0`, true by convention) holds.  The
hypothesis "`f` has monodromy not divisible by `p`" is vacuous at `p = 0` and is omitted.

`paper-p.tex` correspondence: Lemma 6.3 (`lem:allcodim-monodromy`), `p = 0`. -/
theorem finiteType_pointClosureMap_charZero
    (k : Type u) [Field k] [CharZero k]
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [IsDominant f] [IsIntegral X] [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) (x : X) :
    let g := pointClosureSubschemeMap f x (f x) rfl
    letI : IsFinite g := pointClosureSubschemeMap_isFinite f x (f x) rfl
    letI : IsDominant g := pointClosureSubschemeMap_isDominant f x (f x) rfl
    IsGenericallySeparableSchemeMap g ∧ IsPaperPMonodromyNotDivisibleBy 0 g := by
  intro g
  letI : IsFinite g := pointClosureSubschemeMap_isFinite f x (f x) rfl
  letI : IsDominant g := pointClosureSubschemeMap_isDominant f x (f x) rfl
  let J := pointClosureIdealSheaf (f x)
  letI : IsIntegral J.subscheme := pointClosureSubscheme_integral _
  letI : IsIntegral (pointClosureIdealSheaf x).subscheme := pointClosureSubscheme_integral _
  letI : CharZero (J.subscheme.presheaf.stalk (genericPoint J.subscheme)) :=
    charZero_stalk_of_field k (J.subschemeι ≫ s) (genericPoint J.subscheme)
  exact ⟨isGenericallySeparableSchemeMap_of_charZero g, isPaperPMonodromyNotDivisibleBy_zero g⟩

#print axioms finiteType_pointClosureMap_charZero

end Pcf
