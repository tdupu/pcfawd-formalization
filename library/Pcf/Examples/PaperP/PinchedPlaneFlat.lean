/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.PinchedAmbient
public import Pcf.Examples.PaperP.FrobeniusPinchingDelta
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Flatness of the squaring map on the pinched plane's normalization

For `paper-p.tex`, Example `ex:pinched`: the plane map
`f̃(z,w) = (z²,w²)` is finite and flat. Finiteness is proved in
`PinchedBranchExact`; this file proves flatness. The one-variable power
map is flat because `k[x]` is free over `k[x^p]`, as proved in
`FrobeniusPinchingDelta.axisBasis`. The plane map is the tensor product
of two one-variable squaring maps, transported through the standard
algebra equivalence `k[z] ⊗[k] k[w] ≃ₐ[k] k[z,w]`.
-/

@[expose] public section

namespace Pcf.Examples.PaperP.PinchedPlaneFlat

open scoped TensorProduct
open Polynomial MvPolynomial AlgebraicGeometry
open Pcf.Examples.PaperP.FrobeniusPinchingGenerators
open Pcf.Examples.PaperP.FrobeniusPinchingDelta

set_option linter.style.haveILetI false

universe u

variable (k : Type u) [Field k]

/-- The one-variable power map is flat, via the existing free basis
`1, x, …, x^(p-1)` over `k[x^p]`. -/
theorem polynomial_expand_flat (p : ℕ) (hp : 0 < p) :
    (Polynomial.expand k p).toRingHom.Flat := by
  have hleft : (axisPowerMap k p).toRingHom.Flat :=
    RingHom.Flat.of_bijective ⟨axisPowerMap_injective k p hp, axisPowerMap_surjective k p⟩
  have hright : (axisPowersInclusion k p).toRingHom.Flat := by
    haveI := axis_moduleFree k p hp
    change Module.Flat (axisPowers k p) (Polynomial k)
    infer_instance
  have heq : (Polynomial.expand k p).toRingHom =
      (axisPowersInclusion k p).toRingHom.comp (axisPowerMap k p).toRingHom := by
    apply RingHom.ext
    intro q
    exact (axisPowerMap_apply k p q).symm
  rw [heq]
  exact hleft.comp hright

private theorem unit_expand_flat (p : ℕ) (hp : 0 < p) :
    (MvPolynomial.expand p (R := k) (σ := Unit)).toRingHom.Flat := by
  let e : MvPolynomial Unit k ≃ₐ[k] Polynomial k := MvPolynomial.uniqueAlgEquiv k Unit
  have h₁ : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  have h₂ : e.symm.toRingHom.Flat := RingHom.Flat.of_bijective e.symm.bijective
  have hcomp : (MvPolynomial.expand p (R := k) (σ := Unit)) =
      e.symm.toAlgHom.comp ((Polynomial.expand k p).comp e.toAlgHom) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    simp [e, MvPolynomial.expand_X, Polynomial.expand_X]
  rw [show (MvPolynomial.expand p (R := k) (σ := Unit)).toRingHom =
      e.symm.toRingHom.comp ((Polynomial.expand k p).toRingHom.comp e.toRingHom) from
      congrArg AlgHom.toRingHom hcomp]
  exact (h₁.comp (polynomial_expand_flat k p hp)).comp h₂

private def unitSumFin2 : (Unit ⊕ Unit) ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := Fin.cases (Sum.inl ()) (fun _ => Sum.inr ())
  left_inv := by
    intro x
    rcases x with (⟨⟩ | ⟨⟩) <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

private noncomputable def tensorPlaneEquiv :
    MvPolynomial Unit k ⊗[k] MvPolynomial Unit k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  ((MvPolynomial.tensorEquivSum k Unit Unit k).restrictScalars k).trans
    (MvPolynomial.renameEquiv k unitSumFin2)

private theorem tensorSquare_flat :
    (Algebra.TensorProduct.map
      (MvPolynomial.expand 2 (R := k) (σ := Unit))
      (MvPolynomial.expand 2 (R := k) (σ := Unit))).Flat := by
  exact RingHom.Flat.tensorProductMap (unit_expand_flat k 2 (by omega))
    (unit_expand_flat k 2 (by omega))

private theorem tensorPlaneEquiv_x :
    tensorPlaneEquiv k ((X () : MvPolynomial Unit k) ⊗ₜ[k] 1) =
      (X 0 : MvPolynomial (Fin 2) k) := by
  simp [tensorPlaneEquiv, unitSumFin2]

private theorem tensorPlaneEquiv_y :
    tensorPlaneEquiv k (1 ⊗ₜ[k] (X () : MvPolynomial Unit k)) =
      (X 1 : MvPolynomial (Fin 2) k) := by
  simp [tensorPlaneEquiv, unitSumFin2]

private theorem tensorPlaneEquiv_symm_x :
    (tensorPlaneEquiv k).symm (X 0 : MvPolynomial (Fin 2) k) =
      ((X () : MvPolynomial Unit k) ⊗ₜ[k] 1) := by
  apply (tensorPlaneEquiv k).injective
  simp [tensorPlaneEquiv_x]

private theorem tensorPlaneEquiv_symm_y :
    (tensorPlaneEquiv k).symm (X 1 : MvPolynomial (Fin 2) k) =
      (1 ⊗ₜ[k] (X () : MvPolynomial Unit k)) := by
  apply (tensorPlaneEquiv k).injective
  simp [tensorPlaneEquiv_y]

private theorem planeExpand_conj :
    (MvPolynomial.expand 2 (R := k) (σ := Fin 2)) =
      (tensorPlaneEquiv k).toAlgHom.comp
        ((Algebra.TensorProduct.map
          (MvPolynomial.expand 2 (R := k) (σ := Unit))
          (MvPolynomial.expand 2 (R := k) (σ := Unit))).comp
          (tensorPlaneEquiv k).symm.toAlgHom) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
      Function.comp_apply, tensorPlaneEquiv_symm_x, Algebra.TensorProduct.map_tmul,
      MvPolynomial.expand_X, map_one]
    have hpow := Algebra.TensorProduct.tmul_pow (R := k)
      (X () : MvPolynomial Unit k) (1 : MvPolynomial Unit k) 2
    simp only [one_pow] at hpow
    rw [← hpow, map_pow, tensorPlaneEquiv_x]
  · simp only [Fin.mk_one, Fin.isValue, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
      Function.comp_apply, tensorPlaneEquiv_symm_y, Algebra.TensorProduct.map_tmul,
      MvPolynomial.expand_X, map_one]
    have hpow := Algebra.TensorProduct.tmul_pow (R := k)
      (1 : MvPolynomial Unit k) (X () : MvPolynomial Unit k) 2
    simp only [one_pow] at hpow
    rw [← hpow, map_pow, tensorPlaneEquiv_y]

/-- The coordinatewise squaring homomorphism on `k[z,w]` is flat. -/
theorem planeExpand_flat :
    (MvPolynomial.expand 2 (R := k) (σ := Fin 2)).toRingHom.Flat := by
  let e := tensorPlaneEquiv k
  have h₁ : e.symm.toRingHom.Flat := RingHom.Flat.of_bijective e.symm.bijective
  have h₂ : e.toRingHom.Flat := RingHom.Flat.of_bijective e.bijective
  have ht := tensorSquare_flat k
  have h := congrArg AlgHom.toRingHom (planeExpand_conj k)
  rw [h]
  exact (h₁.comp ht).comp h₂

/-- The actual scheme map `f̃ : 𝔸² → 𝔸²` in `ex:pinched` is flat. -/
theorem fTilde_isFlat [CharZero k] :
    Flat (Pcf.Examples.PaperP.PinchedAmbient.fTilde k) := by
  rw [Pcf.Examples.PaperP.PinchedAmbient.fTilde, Flat.SpecMap_iff]
  change (Pcf.Examples.Pinched.squaringMap k).toRingHom.Flat
  rw [Pcf.Examples.PaperP.PinchedAmbient.squaringMap_eq_expand]
  exact planeExpand_flat k

#print axioms polynomial_expand_flat
#print axioms planeExpand_flat
#print axioms fTilde_isFlat

end Pcf.Examples.PaperP.PinchedPlaneFlat
