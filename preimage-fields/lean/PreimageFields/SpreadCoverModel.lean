/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.SpreadCurve
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Models over `R[1/s]` and enlarging `s` (EGA IV §8)

For a `K`-scheme `q : Y ⟶ Spec K` (`K = Frac R`), a *model* over `R[1/s]` is a scheme `𝒴`
quasi-compact, quasi-separated and locally of finite presentation over `Spec R[1/s]` together
with `y : Y ⟶ 𝒴` exhibiting `Y = 𝒴 ×_{R[1/s]} Spec K`.

* `SpreadModel q s hs` — a model of `q` over `R[1/s]`.
* `SpreadModel.baseChange` — enlarging `s` to `s r` (base change along `R[1/s] ⊆ R[1/(s r)]`).
* `SpreadModel.baseChangeHom` — the base change of a morphism of models (a pullback of it,
  `isPullback_baseChangeHom`), compatible with generic fibres (`baseChangeHom_comm`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {R : Type u} {K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

variable (K) in
/-- `Spec K → Spec R[1/s]` (the same morphism as `specAwayGeneric`). -/
noncomputable abbrev awayGeneric (s : R) (hs : s ≠ 0) :
    Spec (.of K) ⟶ Spec (.of (awaySubalgebra K s hs)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (awaySubalgebra K s hs) K))

variable (K) in
/-- `Spec R[1/(s r)] → Spec R[1/s]`. -/
noncomputable def awayIncl {s : R} (hs : s ≠ 0) (r : R) (hsr : s * r ≠ 0) :
    Spec (.of (awaySubalgebra K (s * r) hsr)) ⟶ Spec (.of (awaySubalgebra K s hs)) :=
  Spec.map (CommRingCat.ofHom
    (Subalgebra.inclusion (awaySubalgebra_le_mul (K := K) hs r hsr)).toRingHom)

@[reassoc (attr := simp)]
theorem awayGeneric_comp_awayIncl {s : R} (hs : s ≠ 0) (r : R) (hsr : s * r ≠ 0) :
    awayGeneric K (s * r) hsr ≫ awayIncl K hs r hsr = awayGeneric K s hs := by
  rw [awayGeneric, awayGeneric, awayIncl, ← Spec.map_comp]
  rfl

/-- **A model of `q : Y ⟶ Spec K` over `R[1/s]`**: `𝒴` quasi-compact, quasi-separated and
locally of finite presentation over `Spec R[1/s]`, with `Y = 𝒴 ×_{R[1/s]} Spec K` via `y`. -/
structure SpreadModel {Y : Scheme.{u}} (q : Y ⟶ Spec (.of K)) (s : R) (hs : s ≠ 0) where
  /-- The model `𝒴`. -/
  obj : Scheme.{u}
  /-- The structure morphism `𝒴 ⟶ Spec R[1/s]`. -/
  p : obj ⟶ Spec (.of (awaySubalgebra K s hs))
  /-- The inclusion of the generic fibre. -/
  y : Y ⟶ obj
  lfp : LocallyOfFinitePresentation p
  qc : QuasiCompact p
  qs : QuasiSeparated p
  isPullback : IsPullback y q p (awayGeneric K s hs)

attribute [instance] SpreadModel.lfp SpreadModel.qc SpreadModel.qs

namespace SpreadModel

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {q' : Z ⟶ Spec (.of K)} {s : R}
  {hs : s ≠ 0}

/-- Transport a model along `s = s'`. -/
def cast {s' : R} (hs' : s' ≠ 0) (h : s = s') (M : SpreadModel q s hs) :
    SpreadModel q s' hs' := by
  subst h
  exact M

/-- **Enlarging `s`**: the base change of a model to `R[1/(s r)]`. -/
noncomputable abbrev baseChange (M : SpreadModel q s hs) (r : R) (hsr : s * r ≠ 0) :
    SpreadModel q (s * r) hsr where
  obj := pullback M.p (awayIncl K hs r hsr)
  p := pullback.snd _ _
  y := pullback.lift M.y (q ≫ awayGeneric K (s * r) hsr) (by
    rw [M.isPullback.w, Category.assoc, awayGeneric_comp_awayIncl])
  lfp := inferInstance
  qc := inferInstance
  qs := inferInstance
  isPullback := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, awayGeneric_comp_awayIncl]
    exact M.isPullback

/-- The projection from the base change. -/
noncomputable def baseChangeFst (M : SpreadModel q s hs) (r : R) (hsr : s * r ≠ 0) :
    (M.baseChange r hsr).obj ⟶ M.obj :=
  pullback.fst _ _

@[reassoc (attr := simp)]
theorem y_baseChangeFst (M : SpreadModel q s hs) (r : R) (hsr : s * r ≠ 0) :
    (M.baseChange r hsr).y ≫ M.baseChangeFst r hsr = M.y :=
  pullback.lift_fst _ _ _

/-- The base change of a morphism of models over `R[1/s]`. -/
noncomputable abbrev baseChangeHom {M : SpreadModel q s hs} {N : SpreadModel q' s hs}
    (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (r : R) (hsr : s * r ≠ 0) :
    (M.baseChange r hsr).obj ⟶ (N.baseChange r hsr).obj :=
  pullback.map _ _ _ _ F (𝟙 _) (𝟙 _) (by simp [hF]) (by simp)

variable {M : SpreadModel q s hs} {N : SpreadModel q' s hs}

@[reassoc (attr := simp)]
theorem baseChangeHom_p (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (r : R) (hsr : s * r ≠ 0) :
    baseChangeHom F hF r hsr ≫ (N.baseChange r hsr).p = (M.baseChange r hsr).p := by
  simp [baseChangeHom, baseChange]

theorem baseChangeHom_comm (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (r : R)
    (hsr : s * r ≠ 0) (f : Y ⟶ Z) (hf : f ≫ q' = q) (hFf : M.y ≫ F = f ≫ N.y) :
    (M.baseChange r hsr).y ≫ baseChangeHom F hF r hsr = f ≫ (N.baseChange r hsr).y := by
  apply pullback.hom_ext
  · simp [baseChangeHom, baseChange, hFf]
  · simp [baseChangeHom, baseChange, reassoc_of% hf]

/-- The base change of a morphism of models is a pullback of it. -/
theorem isPullback_baseChangeHom (F : M.obj ⟶ N.obj) (hF : F ≫ N.p = M.p) (r : R)
    (hsr : s * r ≠ 0) :
    IsPullback (M.baseChangeFst r hsr) (baseChangeHom F hF r hsr) F
      (N.baseChangeFst r hsr) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback N.p (awayIncl K hs r hsr))
  have h := IsPullback.of_hasPullback M.p (awayIncl K hs r hsr)
  have e : baseChangeHom F hF r hsr ≫ (N.baseChange r hsr).p = (M.baseChange r hsr).p :=
    baseChangeHom_p F hF r hsr
  change IsPullback _ (baseChangeHom F hF r hsr ≫ (N.baseChange r hsr).p) (F ≫ N.p) _
  rw [e, hF]
  exact h

end SpreadModel

end PreimageFields
