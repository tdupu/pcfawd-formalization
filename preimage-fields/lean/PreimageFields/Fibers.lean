/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.ArithDefs
public import Pcf.Bounding.SchemeExtraction
public import Mathlib.RingTheory.DedekindDomain.Basic
public import PreimageFields.NormalReduction
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Noetherian
public import PreimageFields.Stacks0F32

/-!
# `lem:fibers` (`latex/preimage-fields.tex`), G4 of the arithmetic core

Every residue field `κ(β)`, `β ∈ φ⁻ⁿ(x)`, embeds over `K` in the residue field of a point of
`Ṽₙ` (the normalization of the curve `V` in `Wₙ = X ×_{φⁿ,X,j} (V ∖ {a})`) lying over `a`.
`t ≠ 0` (V is a curve, so `a = V(t)` is not the generic point; without it `Wₙ = ∅`, a
counterexample found by the proving agent with `C = K`, `t = 0`). Stated in the form the
composition uses: every `K`-embedding of that `κ(b)` restricts to a
`K`-embedding of `κ(β)`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

/-- **Stacks 0F32 with 0BQ3**: a finite dominant morphism from an integral scheme onto a locally
Noetherian normal integral scheme is universally open. Proved in `PreimageFields.Stacks0F32` by
going down (Stacks 00H8) and Chevalley (Stacks 00I1) after base change to a polynomial ring.

Stacks 0F32 (Lemma 37.74.2): "Let `f : X → Y` be a morphism of schemes. If `f` is locally
quasi-finite, `Y` is geometrically unibranch and locally Noetherian, and every irreducible
component of `X` dominates an irreducible component of `Y`, then `f` is universally open."
Stacks 0BQ3 (Lemma 28.16.2): "A normal scheme is geometrically unibranch."

Divergence from Stacks: special case. `f` finite (hence locally quasi-finite), `Y` normal
(`Pcf.IsNormalScheme`, hence geometrically unibranch by 0BQ3) and integral, and `X` integral
with `f` dominant (so the unique component of `X` dominates the unique component of `Y`). -/
@[stacks 0F32 "Special case: `f` finite, `Y` normal (0BQ3) integral, `X` integral, `f` dominant."]
theorem universallyOpen_of_isFinite_of_isNormalScheme {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [IsIntegral X] [IsIntegral Y] [Pcf.IsNormalScheme Y] [IsLocallyNoetherian Y]
    [IsDominant f] : UniversallyOpen f :=
  Stacks0F32.universallyOpen_of_isFinite f

theorem surjective_iterHom {X : Scheme.{u}} (φ : X ⟶ X) [Surjective φ] :
    ∀ n, Surjective (iterHom φ n)
  | 0 => by dsimp [iterHom]; infer_instance
  | n + 1 => by
    have := surjective_iterHom φ n
    dsimp [iterHom]
    infer_instance

theorem iterHom_comp_over {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (φ : X ⟶ X) [φ.IsOver (Spec (.of K))] :
    ∀ n, iterHom φ n ≫ (X ↘ Spec (.of K)) = X ↘ Spec (.of K)
  | 0 => by simp [iterHom]
  | n + 1 => by
    simp only [iterHom, Category.assoc, iterHom_comp_over φ n, comp_over]

/-- **`lem:fibers`** (l.333–367), in embedding form. With `Vₙ = X ×_{φⁿ,X,j} V`: `φⁿ` is
universally open (Stacks 0F32), so `Vₙ → V` is open and the part of `Vₙ` over `V ∖ {a}`
(the image of `Wₙ`) is dense in `Vₙ`. The normalization `Ṽₙ` maps to `Vₙ` by an integral, hence
closed, map whose image contains that dense part, so `Ṽₙ → Vₙ` is surjective. A point of `Vₙ`
over `(β, a)` lifts to `b ∈ Ṽₙ`, and `Ṽₙ → Vₙ → X` gives `κ(β) ↪ κ(b)` over `K`. -/
theorem lem_fibers {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [Pcf.IsNormalScheme X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))]
    {C : Type u} [CommRing C] [IsDomain C] [Algebra K C]
    (j : Spec (.of C) ⟶ X)
    (hjK : j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K C)))
    (a : PrimeSpectrum C) (t : C) (ht : t ≠ 0) (ha : a.asIdeal.IsMaximal)
    (hat : a.asIdeal = Ideal.span {t}) (x : X) (hja : j a = x) (n : ℕ) (β : X)
    (hβ : (⇑φ)^[n] β = x) :
    letI := curveVtOver K φ j t n
    ∃ b : curveVt φ j t n, curveVtHom φ j t n b = a ∧
      ∀ τ : ResidueEmbedding K b, ∃ σ : ResidueEmbedding K β, σ.range ≤ τ.range := by
  let := curveVtOver K φ j t n
  -- `a` closed and cut out by `t` are not needed: only `t ≠ 0` is used
  have _ : a.asIdeal.IsMaximal ∧ a.asIdeal = Ideal.span {t} := ⟨ha, hat⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have : Surjective (iterHom φ n) := surjective_iterHom φ n
  have : UniversallyOpen (iterHom φ n) := universallyOpen_of_isFinite_of_isNormalScheme _
  let p2 := pullback.snd (iterHom φ n) j
  let ι : pullback (iterHom φ n) (puncturedCurve t ≫ j) ⟶ pullback (iterHom φ n) j :=
    pullback.map (iterHom φ n) (puncturedCurve t ≫ j) (iterHom φ n) j (𝟙 _) (puncturedCurve t)
      (𝟙 _) (by simp) (by simp)
  have H : curveWHom φ j t n = ι ≫ p2 := by
    simp only [ι, p2, curveWHom, pullback.lift_snd, pullback.map]
    rfl
  have : IsIntegralHom p2 := inferInstanceAs (IsIntegralHom (pullback.snd (iterHom φ n) j))
  let g : curveVt φ j t n ⟶ pullback (iterHom φ n) j :=
    (curveWHom φ j t n).normalizationDesc ι p2 H
  have e : (curveWHom φ j t n).toNormalization ≫ g = ι :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ H
  have hg2 : g ≫ p2 = curveVtHom φ j t n :=
    (curveWHom φ j t n).normalizationDesc_comp ι p2 H
  have : IsIntegralHom (g ≫ p2) := by
    rw [hg2]
    exact inferInstanceAs (IsIntegralHom (curveWHom φ j t n).fromNormalization)
  have : IsIntegralHom g := .of_comp g p2
  -- the image of `Wₙ` is dense in `Vₙ`
  have hdense : Dense (Set.range ι) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨q, hq⟩
    have hopen : IsOpen (p2 '' U) := p2.isOpenMap U hU
    have hbo : (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum C)).Nonempty :=
      ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using ht⟩
    obtain ⟨y, ⟨z, hzU, rfl⟩, hyt⟩ := nonempty_preirreducible_inter
      (X := Spec (.of C)) hopen (PrimeSpectrum.basicOpen t).isOpen ⟨p2 q, q, hq, rfl⟩ hbo
    refine ⟨z, hzU, ?_⟩
    dsimp only [ι]
    rw [Scheme.Pullback.range_map]
    refine ⟨⟨_, rfl⟩, ?_⟩
    have := PrimeSpectrum.localization_away_comap_range (Localization.Away t) t
    rw [← this] at hyt
    exact hyt
  have hsurj : Function.Surjective g := by
    have hcl : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
    have hsub : Set.range ι ⊆ Set.range g := by
      rintro _ ⟨w, rfl⟩
      exact ⟨(curveWHom φ j t n).toNormalization w, by rw [← e]; rfl⟩
    have := hcl.closure_subset_iff.mpr hsub
    rw [hdense.closure_eq] at this
    exact fun p ↦ this (Set.mem_univ p)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback (f := iterHom φ n) (g := j) β a
    (by rw [iterHom_apply, hβ, hja])
  obtain ⟨b, rfl⟩ := hsurj p
  refine ⟨b, by rw [← hg2, Scheme.Hom.comp_apply, hp2], fun τ ↦ ?_⟩
  let h : curveVt φ j t n ⟶ X := g ≫ pullback.fst (iterHom φ n) j
  have : h.IsOver (Spec (.of K)) := ⟨by
    change g ≫ pullback.fst (iterHom φ n) j ≫ (X ↘ Spec (.of K)) =
      curveVtHom φ j t n ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))
    rw [← iterHom_comp_over φ n, ← Category.assoc (pullback.fst _ j), pullback.condition,
      Category.assoc, hjK, ← Category.assoc, ← hg2]⟩
  have hb : h b = β := by rw [Scheme.Hom.comp_apply, hp1]
  have key : ∀ y, h b = y → ∃ σ : ResidueEmbedding K y, σ.range ≤ τ.range := by
    rintro _ rfl
    exact exists_residueEmbedding_range_le h b τ
  exact key β hb

end PreimageFields
