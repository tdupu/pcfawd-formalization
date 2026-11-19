/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.GeometricLengthResidue
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Finiteness of the fibre for a finite morphism

In `def:geometric-length` of `paper-p.tex`, `g : Ã → B̃` is finite. At the
generic point of `E`, the stalk `S = (g_* O_Ã)_E` is a finite
`O_E`-algebra, and the local ring of a divisor `D` over `E` is `S_q` for a
prime `q` of `S`. This module proves that the fibre `S_q / m_E S_q` is then
finite over `κ(E)` (`finite_fibre`). The argument is
`IsArtinianRing.localization_surjective`, applied to the Artinian ring
`S / m_E S`: the map `S / m_E S → S_q / m_E S_q` is surjective.

`length_tensor_fibre_eq_of_finite` combines this with
`GeometricLengthResidue.length_tensor_fibre_eq_kappa`, replacing the
explicit fibre-finiteness hypothesis by finiteness of `S` over `O_E`.
Identifying `S` and `S_q` with scheme stalks of `g` is not done here.
-/

@[expose] public section

open scoped TensorProduct
open IsLocalRing

namespace Pcf.PaperP.GeometricLengthFinite

open GeometricLengthFibre

universe u

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
variable (q : Ideal S) [q.IsPrime]

local notation "Sq" => Localization.AtPrime q

/-- The fibre map `S / m_E S → S_q / m_E S_q`. -/
noncomputable def fibreMap [IsLocalRing A] :
    S ⧸ (maximalIdeal A).map (algebraMap A S) →ₐ[A]
      Sq ⧸ (maximalIdeal A).map (algebraMap A Sq) :=
  Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom A S Sq) <| by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change algebraMap S Sq (algebraMap A S x) ∈ (maximalIdeal A).map (algebraMap A Sq)
    rw [← IsScalarTower.algebraMap_apply]
    exact Ideal.mem_map_of_mem _ hx

/-- For finite `S` over a local ring `A`, the fibre map to the localization
at a prime is surjective. -/
theorem fibreMap_surjective [IsLocalRing A] [Module.Finite A S] :
    Function.Surjective (fibreMap (A := A) q) := by
  let I := (maximalIdeal A).map (algebraMap A S)
  let J := (maximalIdeal A).map (algebraMap A Sq)
  have : (maximalIdeal A).IsMaximal := maximalIdeal.isMaximal A
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have : Module.Finite (A ⧸ maximalIdeal A) (S ⧸ I) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ maximalIdeal A) (S ⧸ I)
  have : IsArtinianRing (S ⧸ I) := IsArtinianRing.of_finite (A ⧸ maximalIdeal A) (S ⧸ I)
  let ψ : S →+* Sq ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap S Sq)
  have hψ : ∀ s, fibreMap (A := A) q (Ideal.Quotient.mk I s) = ψ s := fun _ => rfl
  intro z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl w
  obtain ⟨n, r, hr⟩ := IsArtinian.exists_pow_succ_smul_dvd
    (Ideal.Quotient.mk I (t : S)) (1 : S ⧸ I)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hu : IsUnit (ψ t) := (IsLocalization.map_units Sq t).map (Ideal.Quotient.mk J)
  have key : ψ t * ψ r = 1 := by
    have := congrArg (fibreMap (A := A) q) hr
    simp only [smul_eq_mul, mul_one, ← map_pow, ← map_mul, hψ] at this
    rw [map_mul, map_pow, map_pow, pow_succ, mul_assoc] at this
    exact (hu.pow n).mul_left_cancel (by rw [this, mul_one])
  refine ⟨Ideal.Quotient.mk I (s * r), ?_⟩
  rw [hψ, map_mul]
  have hs : ψ s = Ideal.Quotient.mk J (IsLocalization.mk' Sq s t) * ψ t := by
    simp only [ψ, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
  rw [hs, mul_assoc, key, mul_one]

/-- The fibre `S_q / m_E S_q` is finite over `κ(E)` when `S` is finite over
`O_E`. -/
theorem finite_fibre [IsLocalRing A] [Module.Finite A S] :
    Module.Finite (A ⧸ maximalIdeal A) (Sq ⧸ (maximalIdeal A).map (algebraMap A Sq)) := by
  have : Module.Finite A (Sq ⧸ (maximalIdeal A).map (algebraMap A Sq)) :=
    Module.Finite.of_surjective (fibreMap (A := A) q).toLinearMap (fibreMap_surjective q)
  exact Module.Finite.of_restrictScalars_finite A (A ⧸ maximalIdeal A) _

/-- Source paragraph after `def:geometric-length`, with `g` finite: let
`S` be finite over the discrete valuation ring `O_E`, `q` a prime of `S`
with `O_D = S_q` a discrete valuation ring, and `m_E O_D = m_D ^ e`. After
base change to a perfect `Ω` purely inseparable over `κ(E)`, the fibre
`O_D / m_E O_D` has length `e · [κ(D) : κ(E)]₍insep₎`. -/
theorem length_tensor_fibre_eq_of_finite [IsDomain A] [IsDiscreteValuationRing A]
    [Module.Finite A S] [IsDomain Sq] [IsDiscreteValuationRing Sq]
    [IsLocalHom (algebraMap A Sq)]
    (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω]
    [IsPurelyInseparable (ResidueField A) Ω] [PerfectField Ω] (e : ℕ)
    (he : (maximalIdeal A).map (algebraMap A Sq) = maximalIdeal Sq ^ e) :
    Module.length (Ω ⊗[ResidueField A] Fib A Sq) (Ω ⊗[ResidueField A] Fib A Sq) =
      (e * Field.finInsepDegree (ResidueField A) (ResidueField Sq) : ℕ) := by
  have : Module.Finite (ResidueField A) (Fib A Sq) := finite_fibre q
  exact GeometricLengthResidue.length_tensor_fibre_eq_kappa A Sq Ω e he

end Pcf.PaperP.GeometricLengthFinite
