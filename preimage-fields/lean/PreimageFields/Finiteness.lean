/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.Perfect

/-!
# A finite extension is unramified outside a finite set

Used for `dimZeroCore` (`preimage-fields.tex` l.437–440: "unramified outside the finitely many
primes that ramify in `κ(x)`"). The ramified primes are the contractions of the prime divisors of
the different ideal (`not_dvd_differentIdeal_iff`), which is nonzero.
-/

@[expose] public section

universe u

namespace PreimageFields

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

/-- A finite extension `L/K` (char 0) is unramified outside a finite set of primes of `R`. -/
theorem exists_finite_isUnramifiedOutside [IsDedekindDomain R] [IsFractionRing R K] [CharZero K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    ∃ S : Set (Ideal R), S.Finite ∧ IsUnramifiedOutside R (L := L) S := by
  let B := integralClosure R L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain R K L
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective R K)
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr
    (fun x y h ↦ hinj (by rw [IsScalarTower.algebraMap_apply R B L, h,
      ← IsScalarTower.algebraMap_apply]))
  have : CharZero R := (algebraMap R K).charZero
  have : Algebra.IsAlgebraic (FractionRing R) (FractionRing B) := inferInstance
  have hd : differentIdeal R B ≠ ⊥ := differentIdeal_ne_bot
  let T : Set (IsDedekindDomain.HeightOneSpectrum B) := {v | v.asIdeal ∣ differentIdeal R B}
  have hT : T.Finite := Ideal.finite_factors hd
  refine ⟨(fun v ↦ v.asIdeal.comap (algebraMap R B)) '' T, hT.image _, ?_⟩
  intro 𝔭 _ _ h𝔭 P hP hlo
  by_contra hun
  have hdvd : P ∣ differentIdeal R B := dvd_differentIdeal_iff.mpr hun
  have hP0 : P ≠ ⊥ := fun h ↦ hd (by rw [h] at hdvd; exact zero_dvd_iff.mp hdvd)
  refine h𝔭 ⟨⟨P, hP, hP0⟩, hdvd, ?_⟩
  exact hlo.over.symm
end PreimageFields
