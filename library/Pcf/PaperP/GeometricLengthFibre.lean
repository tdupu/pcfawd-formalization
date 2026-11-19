/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.GeometricLengthInsep
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Geometric length of a fibre: the factor `e · [κ(D) : κ(E)]₍insep₎`

The paragraph following `def:geometric-length` in `paper-p.tex` states that
`ε(D) = e(D/E) · [κ(D) : κ(E)]₍insep₎` is the length of the fibre
`O_{A,D} / m_E O_{A,D}` after base change to a perfect closure of `κ(E)`.

This module proves the algebraic content. Let `K` be a field, `Ω` a perfect
field purely inseparable over `K`, and `F` a local `K`-algebra that is finite
over `K` (the fibre). Then `Ω ⊗[K] F` is local and
`ℓ(Ω ⊗[K] F) = ℓ(F) · [κ(F) : K]₍insep₎` (`length_tensor_eq`). For an
extension of discrete valuation rings `O_E → O_D` with
`m_E O_D = m_D ^ e`, the fibre `F = O_D / m_D ^ e` has `ℓ(F) = e`
(`length_fibre_eq_ramificationIdx`), which gives the source formula
(`length_tensor_fibre_eq`).

The residue field appearing in `length_tensor_fibre_eq` is that of the fibre
`O_D / m_E O_D`, which is `κ(D)`; that identification, finiteness of the
fibre over `κ(E)` (an explicit hypothesis here), and the passage from scheme
stalks of `D` and `E` to these rings are not treated here.
-/

@[expose] public section

open scoped TensorProduct
open IsLocalRing

namespace Pcf.PaperP.GeometricLengthFibre

universe u

/-- Algebra maps from a local ring whose nonunits are nilpotent to a field
factor through the residue field. -/
noncomputable def residueAlgHomEquivOf {k R E : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [Field E] [Algebra k E]
    (h : ∀ x : R, IsNilpotent x ∨ IsUnit x) :
    (ResidueField R →ₐ[k] E) ≃ (R →ₐ[k] E) where
  toFun g := g.comp (Ideal.Quotient.mkₐ k (maximalIdeal R))
  invFun f := Ideal.Quotient.liftₐ (maximalIdeal R) f fun x hx =>
    ((h x).resolve_right ((mem_maximalIdeal x).mp hx) |>.map f).eq_zero
  left_inv g := Ideal.Quotient.algHom_ext k (by ext; rfl)
  right_inv f := by ext; rfl

/-- A ring map out of a field into a nontrivial ring is local. -/
theorem isLocalHom_of_field {k R : Type*} [Field k] [CommRing R] [Nontrivial R]
    (f : k →+* R) : IsLocalHom f :=
  ⟨fun x hx => by
    by_contra h
    rw [isUnit_iff_ne_zero, not_not] at h
    subst h
    simp at hx⟩

variable (K Ω F : Type u) [Field K] [Field Ω] [CommRing F] [IsLocalRing F]
variable [Algebra K F] [Module.Finite K F] [Algebra K Ω] [IsPurelyInseparable K Ω]

include K in
/-- In a finite local algebra over a field, each element is nilpotent or a
unit. -/
theorem fibre_isNilpotent_or_isUnit (y : F) : IsNilpotent y ∨ IsUnit y := by
  have : IsArtinianRing F := IsArtinianRing.of_finite K F
  by_cases hy : IsUnit y
  · exact Or.inr hy
  · left
    have hm : y ∈ (⊥ : Ideal F).jacobson := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact (mem_maximalIdeal y).mpr hy
    rw [IsArtinianRing.jacobson_eq_radical] at hm
    exact (mem_nilradical).mp hm

/-- After purely inseparable base change, each element of `Ω ⊗[K] F` is
nilpotent or a unit. -/
theorem isNilpotent_or_isUnit (x : Ω ⊗[K] F) : IsNilpotent x ∨ IsUnit x := by
  let e := (Algebra.TensorProduct.comm K Ω F).toRingEquiv
  obtain ⟨n, hn, y, hy⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct
    (k := K) (K := Ω) (R := F) (e x)
  have hx : (e x) ^ n = algebraMap F (F ⊗[K] Ω) y := hy.symm
  rcases fibre_isNilpotent_or_isUnit K F y with h | h
  · left
    have : IsNilpotent (e x) := IsNilpotent.of_pow (hx ▸ h.map _)
    simpa using this.map e.symm
  · right
    have : IsUnit (e x) := (isUnit_pow_iff (Nat.pos_iff_ne_zero.mp hn)).mp
      (hx ▸ h.map _)
    simpa using this.map e.symm

omit [IsLocalRing F] [Module.Finite K F] [IsPurelyInseparable K Ω] in
theorem finrank_tensor : Module.finrank Ω (Ω ⊗[K] F) = Module.finrank K F :=
  Module.finrank_baseChange

instance nontrivial_tensor : Nontrivial (Ω ⊗[K] F) := by
  have : Module.Finite Ω (Ω ⊗[K] F) := Module.Finite.base_change K Ω F
  apply Module.nontrivial_of_finrank_pos (R := Ω)
  rw [finrank_tensor]
  exact Module.finrank_pos

instance isLocalRing : IsLocalRing (Ω ⊗[K] F) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have hna : IsNilpotent a := (isNilpotent_or_isUnit K Ω F a).resolve_right ha
  have hnb : IsNilpotent b := (isNilpotent_or_isUnit K Ω F b).resolve_right hb
  exact ((Commute.all a b).isNilpotent_add hna hnb).not_isUnit

instance : IsLocalHom (algebraMap Ω (Ω ⊗[K] F)) := isLocalHom_of_field _

instance : IsLocalHom (algebraMap K F) := isLocalHom_of_field _

/-- The residue field of `Ω ⊗[K] F` has degree `[κ(F) : K]₍sep₎` over `Ω`. -/
theorem finrank_residueField_eq_finSepDegree [PerfectField Ω] :
    Module.finrank Ω (ResidueField (Ω ⊗[K] F)) = Field.finSepDegree K (ResidueField F) := by
  let E := AlgebraicClosure Ω
  have : Module.Finite Ω (Ω ⊗[K] F) := Module.Finite.base_change K Ω F
  have : Module.Finite Ω (ResidueField (Ω ⊗[K] F)) :=
    .of_surjective (Ideal.Quotient.mkₐ Ω (maximalIdeal (Ω ⊗[K] F))).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsSeparable Ω (ResidueField (Ω ⊗[K] F)) := inferInstance
  rw [← AlgHom.card Ω (ResidueField (Ω ⊗[K] F)) E, Fintype.card_eq_nat_card,
    Nat.card_congr ((residueAlgHomEquivOf (isNilpotent_or_isUnit K Ω F)).trans
      ((AlgHom.liftEquiv K Ω F E).symm.trans
        (residueAlgHomEquivOf (fibre_isNilpotent_or_isUnit K F)).symm)),
    Field.finSepDegree_eq_of_isAlgClosed K (ResidueField F) E]

/-- Geometric length of a finite local algebra: after base change to a
perfect `Ω` purely inseparable over `K`,
`ℓ(Ω ⊗[K] F) = ℓ(F) · [κ(F) : K]₍insep₎`. -/
theorem length_tensor_eq [PerfectField Ω] :
    Module.length (Ω ⊗[K] F) (Ω ⊗[K] F) =
      Module.length F F * (Field.finInsepDegree K (ResidueField F) : ℕ∞) := by
  have : Module.Finite Ω (Ω ⊗[K] F) := Module.Finite.base_change K Ω F
  have : IsArtinianRing (Ω ⊗[K] F) := IsArtinianRing.of_finite Ω (Ω ⊗[K] F)
  have : IsNoetherian (Ω ⊗[K] F) (Ω ⊗[K] F) := isNoetherian_of_tower Ω inferInstance
  have : IsArtinianRing F := IsArtinianRing.of_finite K F
  have : IsNoetherian F F := isNoetherian_of_tower K inferInstance
  have h1 := IsLocalRing.length_restrictScalars Ω (Ω ⊗[K] F) (Ω ⊗[K] F)
  have h2 := IsLocalRing.length_restrictScalars K F F
  rw [Module.length_eq_finrank Ω (Ω ⊗[K] F), finrank_tensor,
    ← (Module.length_eq_of_surjective (S := Ω) (R := ResidueField Ω)
      (M := ResidueField (Ω ⊗[K] F)) (residue_surjective)),
    Module.length_eq_finrank, finrank_residueField_eq_finSepDegree] at h1
  rw [Module.length_eq_finrank K F,
    ← (Module.length_eq_of_surjective (S := K) (R := ResidueField K)
      (M := ResidueField F) (residue_surjective)),
    Module.length_eq_finrank, ← Field.finSepDegree_mul_finInsepDegree] at h2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Module.length_ne_top (R := Ω ⊗[K] F) (M := Ω ⊗[K] F))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top (R := F) (M := F))
  rw [← hn] at h1 ⊢
  rw [← hm] at h2 ⊢
  rw [h2] at h1
  have h : m * (Field.finSepDegree K (ResidueField F) * Field.finInsepDegree K (ResidueField F))
      = n * Field.finSepDegree K (ResidueField F) := by exact_mod_cast h1
  have hpos : 0 < Field.finSepDegree K (ResidueField F) := Nat.pos_of_ne_zero (NeZero.ne _)
  have : n = m * Field.finInsepDegree K (ResidueField F) := by
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [← h]; ring
  rw [this]; push_cast; rfl

section DVR

variable (A B : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)]

/-- The fibre `O_D / m_E O_D` of an extension of discrete valuation rings. -/
abbrev Fib := B ⧸ (maximalIdeal A).map (algebraMap A B)

/-- `κ(E) = O_E / m_E` acts on the fibre. -/
noncomputable instance : Algebra (ResidueField A) (Fib A B) :=
  Ideal.Quotient.algebraQuotientMapQuotient

instance : Nontrivial (Fib A B) :=
  Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap A B)).ne

instance : IsLocalRing (Fib A B) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

omit [IsLocalHom (algebraMap A B)] in
/-- If `m_E O_D = m_D ^ e`, the fibre has length `e` over itself. -/
theorem length_fibre_eq (e : ℕ)
    (he : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e) :
    Module.length (Fib A B) (Fib A B) = e := by
  rw [← Module.length_eq_of_surjective (S := B) (R := Fib A B) (M := Fib A B)
    Ideal.Quotient.mk_surjective]
  change Module.length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) = e
  rw [he]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := B) e

/-- Source paragraph after `def:geometric-length`, for an extension of
discrete valuation rings `O_E → O_D` with `m_E O_D = m_D ^ e` and fibre
finite over `κ(E)`: after base change to a perfect `Ω` purely inseparable
over `κ(E)`, the fibre has length `e · [κ : κ(E)]₍insep₎`, where `κ` is the
residue field of the fibre. -/
theorem length_tensor_fibre_eq (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω]
    [IsPurelyInseparable (ResidueField A) Ω] [PerfectField Ω]
    [Module.Finite (ResidueField A) (Fib A B)] (e : ℕ)
    (he : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e) :
    Module.length (Ω ⊗[ResidueField A] Fib A B) (Ω ⊗[ResidueField A] Fib A B) =
      (e * Field.finInsepDegree (ResidueField A) (ResidueField (Fib A B)) : ℕ) := by
  rw [length_tensor_eq, length_fibre_eq A B e he]
  push_cast; rfl

end DVR

end Pcf.PaperP.GeometricLengthFibre
