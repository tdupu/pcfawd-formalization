/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianCurve
public import Pcf.Bounding.DivisorLift
public import Pcf.Bounding.PcfAllTheWayDownScheme
public import Mathlib.Logic.Function.Iterate

/-!
# Constant-coordinate curves and periodic divisor supports

This module formalizes the final containment argument in
`paper-p.tex`, `ex:periodic-curve-no-divisor`, for the actual underlying point
sets of product group schemes. The hypotheses explicitly require the missing
classification of periodic integral effective divisor supports and stability
of those supports under images. It does not prove those geometric hypotheses.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace

namespace Pcf.PaperP.AbelianDivisorContainment

universe u

variable (k : Type u) [Field k]
variable (G H : Over (Spec (.of k))) [GrpObj G] [GrpObj H]

noncomputable abbrev doublePointMap : (G ⊗ H).left → (G ⊗ H).left :=
  (AbelianDouble.doubleMap k (G ⊗ H)).left

noncomputable abbrev stepPoint (t : 𝟙_ (Over (Spec (.of k))) ⟶ H) :
    𝟙_ (Over (Spec (.of k))) ⟶ H :=
  t ≫ AbelianDouble.doubleMap k H

/-- The underlying support of a divisor of the form `{e} × H`. -/
def vertical (e : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    Set (G ⊗ H).left :=
  {x | (fst G H).left x = e.left (IsLocalRing.closedPoint k)}

omit [GrpObj G] [GrpObj H] in
/-- A constant-coordinate copy of `G` cannot lie inside `{e} × H` when
`G` has more than one scheme point. -/
theorem carrier_not_subset_vertical [Nontrivial G.left]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (e : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    ¬ AbelianCurve.carrier k G H t ⊆ vertical k G H e := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (e.left (IsLocalRing.closedPoint k))
  have hmem : (AbelianCurve.inclusion k G H t).left x ∈
      AbelianCurve.carrier k G H t := ⟨x, rfl⟩
  have hv := h hmem
  have hproj : (fst G H).left ((AbelianCurve.inclusion k G H t).left x) = x := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left,
      AbelianCurve.inclusion_fst, Over.id_left]
    rfl
  exact hx (hproj.symm.trans hv)

/-- The closed curve's image after `n` doublings is the corresponding
constant-coordinate curve at the `n`-fold doubled point. -/
theorem iterate_image_carrier
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (h2 : Function.Surjective (AbelianDouble.doubleMap k G).left)
    (n : ℕ) :
    (doublePointMap k G H)^[n] '' AbelianCurve.carrier k G H t =
      AbelianCurve.carrier k G H ((stepPoint k H)^[n] t) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp, ih]
      rw [AbelianCurve.carrier_double k G H _ h2]
      rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply']

/-- A support is periodic under product doubling. -/
def IsPeriodic (D : Set (G ⊗ H).left) : Prop :=
  ∃ p : ℕ, 0 < p ∧ (doublePointMap k G H)^[p] '' D = D

/-- A support whose image becomes periodic under product doubling. -/
def IsPreperiodic (D : Set (G ⊗ H).left) : Prop :=
  ∃ n p : ℕ, 0 < p ∧
    (doublePointMap k G H)^[p] '' ((doublePointMap k G H)^[n] '' D) =
      (doublePointMap k G H)^[n] '' D

/-- The supports of actual codimension-one integral closed subschemes of the
product scheme. -/
def divisorSupports : Set (Set (G ⊗ H).left) :=
  {D | ∃ P : Pcf.SchemeDivisorPoint (G ⊗ H).left,
    D = closure ({P.1} : Set (G ⊗ H).left)}

/-- A finite dominant doubling morphism preserves the support of an actual
integral effective divisor. -/
theorem divisorSupports_image
    [IsIntegral (G ⊗ H).left]
    [IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [IsDominant (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [∀ U : (G ⊗ H).left.affineOpens, Algebra k Γ((G ⊗ H).left, U)]
    [∀ U : (G ⊗ H).left.affineOpens,
      Algebra.FiniteType k Γ((G ⊗ H).left, U)]
    (D : Set (G ⊗ H).left) (hD : D ∈ divisorSupports k G H) :
    doublePointMap k G H '' D ∈ divisorSupports k G H := by
  obtain ⟨P, rfl⟩ := hD
  exact ⟨P.mapFiniteDominantFiniteType
    (AbelianDouble.doubleMap k (G ⊗ H)).left k,
    P.finiteImage_closure (AbelianDouble.doubleMap k (G ⊗ H)).left k⟩

/-- Every iterate of a finite dominant doubling morphism preserves actual
integral effective divisor supports. -/
theorem divisorSupports_iterate_image
    [IsIntegral (G ⊗ H).left]
    [IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [IsDominant (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [∀ U : (G ⊗ H).left.affineOpens, Algebra k Γ((G ⊗ H).left, U)]
    [∀ U : (G ⊗ H).left.affineOpens,
      Algebra.FiniteType k Γ((G ⊗ H).left, U)]
    (D : Set (G ⊗ H).left) (hD : D ∈ divisorSupports k G H)
    (n : ℕ) :
    (doublePointMap k G H)^[n] '' D ∈ divisorSupports k G H := by
  induction n with
  | zero => simpa using hD
  | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact divisorSupports_image k G H _ ih

/-- Conditional final step of the manuscript proof, now for actual scheme
point sets. The classification and image-stability hypotheses are the
remaining abelian-variety geometry; `Divisor` is intended to be the set of
supports of integral effective divisors. -/
theorem no_preperiodic_divisor_contains_carrier [Nontrivial G.left]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (h2 : Function.Surjective (AbelianDouble.doubleMap k G).left)
    (Divisor : Set (Set (G ⊗ H).left))
    (himage : ∀ D ∈ Divisor, ∀ n : ℕ,
      (doublePointMap k G H)^[n] '' D ∈ Divisor)
    (hclass : ∀ D ∈ Divisor, IsPeriodic k G H D →
      ∃ e : 𝟙_ (Over (Spec (.of k))) ⟶ G, D = vertical k G H e)
    (D : Set (G ⊗ H).left) (hD : D ∈ Divisor)
    (hpre : IsPreperiodic k G H D) :
    ¬ AbelianCurve.carrier k G H t ⊆ D := by
  intro hcontain
  obtain ⟨n, p, hp, hperiodic⟩ := hpre
  let Dn := (doublePointMap k G H)^[n] '' D
  have hDn : Dn ∈ Divisor := himage D hD n
  obtain ⟨e, he⟩ := hclass Dn hDn ⟨p, hp, hperiodic⟩
  have hcurve : AbelianCurve.carrier k G H ((stepPoint k H)^[n] t) ⊆ Dn := by
    rw [← iterate_image_carrier k G H t h2 n]
    exact Set.image_mono hcontain
  rw [he] at hcurve
  exact carrier_not_subset_vertical k G H _ e hcurve

/-- The final no-containment deduction for actual integral effective divisor
supports. Finite dominance supplies image stability; the remaining hypothesis
is precisely the periodic-divisor classification for the abelian product. -/
theorem no_preperiodic_actual_divisor_contains_carrier
    [Nontrivial G.left] [IsIntegral (G ⊗ H).left]
    [IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [IsDominant (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [∀ U : (G ⊗ H).left.affineOpens, Algebra k Γ((G ⊗ H).left, U)]
    [∀ U : (G ⊗ H).left.affineOpens,
      Algebra.FiniteType k Γ((G ⊗ H).left, U)]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (h2 : Function.Surjective (AbelianDouble.doubleMap k G).left)
    (hclass : ∀ P : Pcf.SchemeDivisorPoint (G ⊗ H).left,
      IsPeriodic k G H (closure ({P.1} : Set (G ⊗ H).left)) →
      ∃ e : 𝟙_ (Over (Spec (.of k))) ⟶ G,
        closure ({P.1} : Set (G ⊗ H).left) = vertical k G H e)
    (D : Pcf.SchemeDivisorPoint (G ⊗ H).left)
    (hpre : IsPreperiodic k G H
      (closure ({D.1} : Set (G ⊗ H).left))) :
    ¬ AbelianCurve.carrier k G H t ⊆
      closure ({D.1} : Set (G ⊗ H).left) := by
  apply no_preperiodic_divisor_contains_carrier k G H t h2
    (divisorSupports k G H)
    (fun S hS n ↦ divisorSupports_iterate_image k G H S hS n)
    (fun S hS hperiodic ↦ ?_) _ ⟨D, rfl⟩ hpre
  obtain ⟨P, rfl⟩ := hS
  exact hclass P hperiodic

set_option linter.style.haveILetI false in
/-- The same conditional result with the finite-type hypothesis expressed as
the usual structure-morphism condition for a variety over `k`. -/
theorem no_preperiodic_actual_divisor_contains_carrier_of_variety
    [Nontrivial G.left] [IsIntegral (G ⊗ H).left]
    [IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [IsDominant (AbelianDouble.doubleMap k (G ⊗ H)).left]
    [LocallyOfFiniteType (G ⊗ H).hom]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (h2 : Function.Surjective (AbelianDouble.doubleMap k G).left)
    (hclass : ∀ P : Pcf.SchemeDivisorPoint (G ⊗ H).left,
      IsPeriodic k G H (closure ({P.1} : Set (G ⊗ H).left)) →
      ∃ e : 𝟙_ (Over (Spec (.of k))) ⟶ G,
        closure ({P.1} : Set (G ⊗ H).left) = vertical k G H e)
    (D : Pcf.SchemeDivisorPoint (G ⊗ H).left)
    (hpre : IsPreperiodic k G H
      (closure ({D.1} : Set (G ⊗ H).left))) :
    ¬ AbelianCurve.carrier k G H t ⊆
      closure ({D.1} : Set (G ⊗ H).left) := by
  letI (U : (G ⊗ H).left.affineOpens) :=
    Pcf.schemeAffineAlgebraOfField k (G ⊗ H).hom U
  letI (U : (G ⊗ H).left.affineOpens) :=
    Pcf.schemeAffineAlgebraOfField_finiteType k (G ⊗ H).hom U
  exact no_preperiodic_actual_divisor_contains_carrier
    k G H t h2 hclass D hpre

end Pcf.PaperP.AbelianDivisorContainment
