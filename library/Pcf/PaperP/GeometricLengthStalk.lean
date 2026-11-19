/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.GeometricLengthFibre
public import Pcf.Bounding.SchemeDeltaDynamics
public import Mathlib.RingTheory.Henselian

/-!
# Geometric length on scheme stalks

The paragraph after `def:geometric-length` in `paper-p.tex` reads
`ε_g(D) = e(D/E) · [κ(D) : κ(E)]₍insep₎` as the length of the fibre
`O_{Ã,D} / m_E O_{Ã,D}` after base change to a perfect closure of `κ(E)`.
The project's `Pcf.schemeDivisorDelta` encodes the product, with `e` given by
Mathlib's `Ideal.ramificationIdx` of the stalk map.

This module connects the two. For a local homomorphism of local rings
`A → B` (no DVR hypothesis), `ramificationIdx_eq_length` identifies
`(m_B).ramificationIdx A` with `ℓ_B(B / m_A B)` when this length is finite,
and `length_tensor_fibre_eq` gives
`ℓ(Ω ⊗ B / m_A B) = e · [κ(B) : κ(A)]₍insep₎` for perfect `Ω` purely
inseparable over `κ(A)`, provided the fibre is finite over `κ(A)`.
`length_tensor_stalkFibre_eq_schemeDivisorDelta` specializes to the stalk map
of a scheme morphism, giving the source's identification with
`schemeDivisorDelta`.

Finiteness of the stalk fibre over `κ(E)` is derived from quasi-finiteness
of the stalk map (`finite_fibre_of_quasiFinite`), so the bridge holds for
locally quasi-finite and in particular finite morphisms
(`length_tensor_stalkFibre_eq_schemeDivisorDelta_of_isFinite`).
-/

@[expose] public section

open scoped TensorProduct
open IsLocalRing CategoryTheory AlgebraicGeometry

namespace Pcf.PaperP.GeometricLengthStalk

universe u

section Algebra

variable (A B : Type u) [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  [Algebra A B] [IsLocalHom (algebraMap A B)]

/-- The ideal `m_A B`. -/
abbrev fibreIdeal : Ideal B := (maximalIdeal A).map (algebraMap A B)

/-- A local ring is its own localization at the maximal ideal. -/
noncomputable def toLoc : B ≃ₐ[B] Localization.AtPrime (maximalIdeal B) :=
  IsLocalization.atUnits B (maximalIdeal B).primeCompl
    (S := Localization.AtPrime (maximalIdeal B)) fun _ hx =>
      (IsLocalRing.notMem_maximalIdeal.mp hx)

theorem toLoc_apply (b : B) : toLoc B b = algebraMap B _ b := by
  simpa using (toLoc B).commutes b

theorem fibreIdeal_le : fibreIdeal A B ≤ maximalIdeal B :=
  le_maximalIdeal (map_maximalIdeal_lt_top (algebraMap A B)).ne

instance isLocalHom_mk : IsLocalHom (Ideal.Quotient.mk (fibreIdeal A B)) :=
  isLocalHom_of_le_jacobson_bot _ <| by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact fibreIdeal_le A B

instance : Nontrivial (B ⧸ fibreIdeal A B) :=
  Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap A B)).ne

instance : IsLocalRing (B ⧸ fibreIdeal A B) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

noncomputable instance : Algebra (ResidueField A) (B ⧸ fibreIdeal A B) :=
  Ideal.Quotient.algebraQuotientMapQuotient

omit [IsLocalHom (algebraMap A B)] in
/-- The localized fibre has the same length as the fibre. -/
theorem length_loc_fibre :
    Module.length (Localization.AtPrime (maximalIdeal B))
        (Localization.AtPrime (maximalIdeal B) ⧸
          (maximalIdeal A).map (algebraMap A (Localization.AtPrime (maximalIdeal B)))) =
      Module.length B (B ⧸ fibreIdeal A B) := by
  let Bq := Localization.AtPrime (maximalIdeal B)
  have hsurj : Function.Surjective (algebraMap B Bq) := by
    intro y
    obtain ⟨b, rfl⟩ := (toLoc B).surjective y
    exact ⟨b, (toLoc_apply B b).symm⟩
  rw [← Module.length_eq_of_surjective (S := B) hsurj]
  have hJ : (maximalIdeal A).map (algebraMap A Bq) =
      (fibreIdeal A B).map ((toLoc B : B ≃ₐ[B] Bq) : B →+* Bq) := by
    have h : ((toLoc B : B ≃ₐ[B] Bq) : B →+* Bq) = algebraMap B Bq :=
      RingHom.ext (toLoc_apply B)
    rw [h, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact ((Ideal.quotientEquivAlg (fibreIdeal A B) _ (toLoc B) hJ).toLinearEquiv.length_eq).symm

/-- When the fibre has finite length, Mathlib's ramification index of `m_B`
over `A` is the length of `B / m_A B`. -/
theorem ramificationIdx_eq_length (h : Module.length B (B ⧸ fibreIdeal A B) ≠ ⊤) :
    ((maximalIdeal B).ramificationIdx A : ℕ∞) = Module.length B (B ⧸ fibreIdeal A B) := by
  rw [Ideal.ramificationIdx_eq (maximalIdeal A), length_loc_fibre, ENat.natCast_toNat h]

/-- The residue field of the fibre `B / m_A B` is `κ(B)`, as a `κ(A)`-algebra. -/
noncomputable def residueEquiv :
    ResidueField B ≃ₐ[ResidueField A] ResidueField (B ⧸ fibreIdeal A B) :=
  AlgEquiv.ofRingEquiv
    (f := RingEquiv.ofBijective (ResidueField.map (Ideal.Quotient.mk (fibreIdeal A B)))
      ⟨(ResidueField.map _).injective, fun y => by
        obtain ⟨z, rfl⟩ := residue_surjective y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨residue B b, rfl⟩⟩)
    fun x => by
      obtain ⟨a, rfl⟩ := residue_surjective x
      rfl

omit [IsLocalRing B] [IsLocalHom (algebraMap A B)] in
/-- A quasi-finite algebra over a local ring has fibre finite over `κ(A)`. -/
theorem finite_fibre_of_quasiFinite [Algebra.QuasiFinite A B] :
    Module.Finite (ResidueField A) (B ⧸ fibreIdeal A B) := by
  have : IsScalarTower A (ResidueField A) (B ⧸ fibreIdeal A B) :=
    inferInstanceAs (IsScalarTower A (A ⧸ maximalIdeal A) (B ⧸ fibreIdeal A B))
  have : Algebra.QuasiFinite (ResidueField A) (B ⧸ fibreIdeal A B) :=
    Algebra.QuasiFinite.of_restrictScalars A _ _
  exact Module.Finite.of_quasiFinite

/-- Algebraic bridge: for a local homomorphism `A → B` with fibre finite over
`κ(A)`, perfect base change of the fibre has length
`e · [κ(B) : κ(A)]₍insep₎`, with `e` Mathlib's ramification index. -/
theorem length_tensor_fibre_eq (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω]
    [IsPurelyInseparable (ResidueField A) Ω] [PerfectField Ω]
    [Module.Finite (ResidueField A) (B ⧸ fibreIdeal A B)] :
    Module.length (Ω ⊗[ResidueField A] (B ⧸ fibreIdeal A B))
        (Ω ⊗[ResidueField A] (B ⧸ fibreIdeal A B)) =
      ((maximalIdeal B).ramificationIdx A *
        Field.finInsepDegree (ResidueField A) (ResidueField B) : ℕ) := by
  have : IsArtinianRing (B ⧸ fibreIdeal A B) :=
    IsArtinianRing.of_finite (ResidueField A) _
  have : IsNoetherian (B ⧸ fibreIdeal A B) (B ⧸ fibreIdeal A B) :=
    isNoetherian_of_tower (ResidueField A) inferInstance
  have hF : Module.length (B ⧸ fibreIdeal A B) (B ⧸ fibreIdeal A B) =
      Module.length B (B ⧸ fibreIdeal A B) :=
    (Module.length_eq_of_surjective (S := B) Ideal.Quotient.mk_surjective).symm
  have hfin : Module.length B (B ⧸ fibreIdeal A B) ≠ ⊤ := hF ▸ Module.length_ne_top
  rw [GeometricLengthFibre.length_tensor_eq, hF, ← ramificationIdx_eq_length A B hfin,
    ← Field.finInsepDegree_eq_of_equiv _ _ _ (residueEquiv A B)]
  push_cast; rfl

end Algebra

section Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Source paragraph after `def:geometric-length`, on actual scheme stalks:
for a morphism `f : X ⟶ Y` and a divisor point `d`, if the stalk fibre
`O_{X,d} / m_{f d} O_{X,d}` is finite over `κ(f d)`, then its base change to a
perfect `Ω` purely inseparable over `κ(f d)` has length
`schemeDivisorDelta f d = e_f(d) · [κ(d) : κ(f d)]₍insep₎`. -/
theorem length_tensor_stalkFibre_eq_schemeDivisorDelta (d : SchemeDivisorPoint X)
    (Ω : Type u) [Field Ω] [Algebra (ResidueField (Y.presheaf.stalk (f d.1))) Ω]
    [IsPurelyInseparable (ResidueField (Y.presheaf.stalk (f d.1))) Ω] [PerfectField Ω] :
    letI := (f.stalkMap d.1).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap d.1).hom)
    ∀ [Module.Finite (ResidueField (Y.presheaf.stalk (f d.1)))
        (X.presheaf.stalk d.1 ⧸ fibreIdeal (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1))],
    Module.length
        (Ω ⊗[ResidueField (Y.presheaf.stalk (f d.1))]
          (X.presheaf.stalk d.1 ⧸ fibreIdeal (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)))
        (Ω ⊗[ResidueField (Y.presheaf.stalk (f d.1))]
          (X.presheaf.stalk d.1 ⧸ fibreIdeal (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1))) =
      (schemeDivisorDelta f d : ℕ∞) := by
  let := (f.stalkMap d.1).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap d.1).hom)
  intro _
  rw [length_tensor_fibre_eq]
  unfold schemeDivisorDelta schemeDivisorRamificationIdx
  congr 3

/-- The stalk bridge for a locally quasi-finite morphism, with fibre
finiteness derived: the perfect base change of the stalk fibre at a divisor
point `d` has length `schemeDivisorDelta f d`. -/
theorem length_tensor_stalkFibre_eq_schemeDivisorDelta_of_locallyQuasiFinite
    [LocallyQuasiFinite f] (d : SchemeDivisorPoint X)
    (Ω : Type u) [Field Ω] [Algebra (ResidueField (Y.presheaf.stalk (f d.1))) Ω]
    [IsPurelyInseparable (ResidueField (Y.presheaf.stalk (f d.1))) Ω] [PerfectField Ω] :
    letI := (f.stalkMap d.1).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap d.1).hom)
    Module.length
        (Ω ⊗[ResidueField (Y.presheaf.stalk (f d.1))]
          (X.presheaf.stalk d.1 ⧸ fibreIdeal (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)))
        (Ω ⊗[ResidueField (Y.presheaf.stalk (f d.1))]
          (X.presheaf.stalk d.1 ⧸ fibreIdeal (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1))) =
      (schemeDivisorDelta f d : ℕ∞) := by
  let := (f.stalkMap d.1).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap d.1).hom)
  have : Algebra.QuasiFinite (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1) :=
    f.quasiFiniteAt d.1
  have := finite_fibre_of_quasiFinite (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)
  exact length_tensor_stalkFibre_eq_schemeDivisorDelta f d Ω

/-- Source setting of `def:geometric-length`: `g` finite. Then for every
divisor point `d`, `ε_g(d) = schemeDivisorDelta g d` is the length of the
stalk fibre after base change to a perfect `Ω` purely inseparable over
`κ(g d)`. -/
theorem length_tensor_stalkFibre_eq_schemeDivisorDelta_of_isFinite
    [IsFinite f] (d : SchemeDivisorPoint X)
    (Ω : Type u) [Field Ω] [Algebra (ResidueField (Y.presheaf.stalk (f d.1))) Ω]
    [IsPurelyInseparable (ResidueField (Y.presheaf.stalk (f d.1))) Ω] [PerfectField Ω] :
    letI := (f.stalkMap d.1).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap d.1).hom)
    Module.length
        (Ω ⊗[ResidueField (Y.presheaf.stalk (f d.1))]
          (X.presheaf.stalk d.1 ⧸ fibreIdeal (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1)))
        (Ω ⊗[ResidueField (Y.presheaf.stalk (f d.1))]
          (X.presheaf.stalk d.1 ⧸ fibreIdeal (Y.presheaf.stalk (f d.1)) (X.presheaf.stalk d.1))) =
      (schemeDivisorDelta f d : ℕ∞) :=
  length_tensor_stalkFibre_eq_schemeDivisorDelta_of_locallyQuasiFinite f d Ω

end Scheme

end Pcf.PaperP.GeometricLengthStalk
