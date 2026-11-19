/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.GeometricLengthFibre
public import Mathlib.RingTheory.Henselian

/-!
# The residue field of the fibre is `κ(D)`

`GeometricLengthFibre.length_tensor_fibre_eq` computes the geometric length
of the fibre `O_D / m_E O_D` of a local extension of discrete valuation rings
in terms of the residue field of the fibre. This module identifies that
residue field with `κ(D)` as a `κ(E)`-algebra (`residueEquiv`), giving the
source formula `ε(D) = e(D/E) · [κ(D) : κ(E)]₍insep₎` in the form stated in
`paper-p.tex` after `def:geometric-length` (`length_tensor_fibre_eq_kappa`).

Finiteness of the fibre over `κ(E)` stays an explicit hypothesis, and the
passage from scheme stalks of `D` and `E` to these rings is not treated here.
-/

@[expose] public section

open scoped TensorProduct
open IsLocalRing

namespace Pcf.PaperP.GeometricLengthResidue

open GeometricLengthFibre

universe u

variable (A B : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)]

/-- The ideal `m_E O_D` lies in `m_D`. -/
theorem map_le_maximalIdeal :
    (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
  le_maximalIdeal (map_maximalIdeal_lt_top (algebraMap A B)).ne

instance isLocalHom_mk :
    IsLocalHom (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) :=
  isLocalHom_of_le_jacobson_bot _ <| by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact map_le_maximalIdeal A B

/-- The residue map `κ(D) → κ(O_D / m_E O_D)`. -/
noncomputable abbrev residueMap : ResidueField B →+* ResidueField (Fib A B) :=
  ResidueField.map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)))

theorem residueMap_bijective : Function.Bijective (residueMap A B) := by
  refine ⟨(residueMap A B).injective, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨residue B b, rfl⟩

/-- The residue field of the fibre `O_D / m_E O_D` is `κ(D)`, as a
`κ(E)`-algebra. -/
noncomputable def residueEquiv : ResidueField B ≃ₐ[ResidueField A] ResidueField (Fib A B) :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (residueMap A B) (residueMap_bijective A B))
    fun x => by
      obtain ⟨a, rfl⟩ := residue_surjective x
      rfl

theorem finInsepDegree_fibre_eq :
    Field.finInsepDegree (ResidueField A) (ResidueField (Fib A B)) =
      Field.finInsepDegree (ResidueField A) (ResidueField B) :=
  (Field.finInsepDegree_eq_of_equiv _ _ _ (residueEquiv A B)).symm

/-- Source paragraph after `def:geometric-length`, for a local extension of
discrete valuation rings `O_E → O_D` with `m_E O_D = m_D ^ e` and fibre
finite over `κ(E)`: after base change to a perfect `Ω` purely inseparable
over `κ(E)`, the fibre `O_D / m_E O_D` has length
`e · [κ(D) : κ(E)]₍insep₎`. -/
theorem length_tensor_fibre_eq_kappa (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω]
    [IsPurelyInseparable (ResidueField A) Ω] [PerfectField Ω]
    [Module.Finite (ResidueField A) (Fib A B)] (e : ℕ)
    (he : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e) :
    Module.length (Ω ⊗[ResidueField A] Fib A B) (Ω ⊗[ResidueField A] Fib A B) =
      (e * Field.finInsepDegree (ResidueField A) (ResidueField B) : ℕ) := by
  rw [length_tensor_fibre_eq A B Ω e he, finInsepDegree_fibre_eq]

end Pcf.PaperP.GeometricLengthResidue
