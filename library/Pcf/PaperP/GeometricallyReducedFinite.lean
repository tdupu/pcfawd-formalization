/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Pcf.Stacks.Purity.DiscriminantGlobal
public import Pcf.PaperP.BranchZero

/-!
# Geometric reducedness of finite algebras over fields

The paragraph after `lem:branch-zero` in `paper-p.tex` asserts, in any
characteristic, that a finite fibre over a field is geometrically reduced
exactly when it is étale. This file proves the algebraic criterion. It is
used to compare the full differential-support branch locus with geometric
reducedness of scheme fibres.
-/

@[expose] public section

set_option linter.style.haveILetI false

open scoped TensorProduct

namespace Pcf.PaperP

universe u v

/-- A finite algebra over a field is geometrically reduced exactly when it is
formally unramified. The forward direction uses reducedness after algebraic
closure, Artinian local factors, and faithfully flat descent. -/
theorem finiteAlgebra_isGeometricallyReduced_iff_formallyUnramified
    (K A : Type u) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] :
    Algebra.IsGeometricallyReduced K A ↔ Algebra.FormallyUnramified K A := by
  constructor
  · intro hgeom
    let Ω := AlgebraicClosure K
    have hred : IsReduced (Ω ⊗[K] A) :=
      (Algebra.isGeometricallyReduced_field_iff K A).mp hgeom
    letI : IsReduced (Ω ⊗[K] A) := hred
    have : Module.Finite Ω (Ω ⊗[K] A) := Module.Finite.base_change K Ω A
    have : IsArtinianRing (Ω ⊗[K] A) := IsArtinianRing.of_finite Ω _
    have hunr : Algebra.FormallyUnramified Ω (Ω ⊗[K] A) := by
      rw [Algebra.formallyUnramified_iff_forall]
      intro q
      let L := Localization.AtPrime q.asIdeal
      have : IsArtinianRing L :=
        IsArtinianRing.localization_artinian q.asIdeal.primeCompl L
      have : IsField L := IsArtinianRing.isField_of_isReduced_of_isLocalRing L
      letI : Field L := this.toField
      have : Module.Finite Ω L := Module.Finite.of_surjective
        (IsScalarTower.toAlgHom Ω (Ω ⊗[K] A) L).toLinearMap
        (IsArtinianRing.localization_surjective q.asIdeal.primeCompl L)
      exact Algebra.FormallyUnramified.of_isSeparable Ω L
    letI : Algebra.FormallyUnramified Ω (Ω ⊗[K] A) := hunr
    exact Algebra.FormallyUnramified.of_formallyUnramified_tensorProduct_of_faithfullyFlat Ω
  · intro hunr
    letI : Algebra.FormallyUnramified K A := hunr
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact Algebra.FormallyUnramified.isReduced_of_field
      (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] A)

/-- The algebraic-closure test implies reducedness after **every** field
extension, including extensions in another universe. This supplies the usual
geometric meaning of `IsGeometricallyReduced` for finite field algebras. -/
theorem finiteAlgebra_baseChange_isReduced_of_geometricallyReduced
    (K A : Type u) (Ω : Type v) [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [Field Ω] [Algebra K Ω]
    (h : Algebra.IsGeometricallyReduced K A) : IsReduced (Ω ⊗[K] A) := by
  letI : Algebra.FormallyUnramified K A :=
    (finiteAlgebra_isGeometricallyReduced_iff_formallyUnramified K A).mp h
  exact Algebra.FormallyUnramified.isReduced_of_field Ω (Ω ⊗[K] A)

/-- For finite algebras over fields, geometric reducedness is equivalent to
reducedness after every field extension. -/
theorem finiteAlgebra_isGeometricallyReduced_iff_forall_baseChange_isReduced
    (K A : Type u) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] :
    Algebra.IsGeometricallyReduced K A ↔
      ∀ (Ω : Type u) [Field Ω] [Algebra K Ω], IsReduced (Ω ⊗[K] A) := by
  constructor
  · intro h Ω _ _
    exact finiteAlgebra_baseChange_isReduced_of_geometricallyReduced K A Ω h
  · intro h
    exact (Algebra.isGeometricallyReduced_field_iff K A).mpr (h (AlgebraicClosure K))

/-- For a finite algebra `S/R`, the fibre over `p` is geometrically reduced
exactly when `S/R` is unramified at every prime over `p`. This has no
characteristic restriction. -/
theorem finiteFiber_isGeometricallyReduced_iff_forall_unramifiedAt
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime] :
    Algebra.IsGeometricallyReduced p.ResidueField (p.Fiber S) ↔
      ∀ Q : p.primesOver S, Algebra.IsUnramifiedAt R Q.1 := by
  have : Module.Finite p.ResidueField (p.Fiber S) := inferInstance
  rw [finiteAlgebra_isGeometricallyReduced_iff_formallyUnramified]
  constructor
  · intro h Q
    letI : Algebra.FormallyUnramified p.ResidueField (p.Fiber S) := h
    have : Algebra.FormallyEtale p.ResidueField (p.Fiber S) :=
      Algebra.FormallyEtale.of_formallyUnramified_of_field _ _
    exact Pcf.Stacks.Algebra.isUnramifiedAt_of_formallyEtale_fiber p Q.1
  · intro h
    rw [Algebra.formallyUnramified_iff_forall]
    intro q
    let Q : p.primesOver S :=
      (PrimeSpectrum.primesOverOrderIsoFiber R S p).symm q
    have hQ : Q.1 = q.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom := rfl
    letI : Algebra.IsUnramifiedAt R Q.1 := h Q
    exact Algebra.IsUnramifiedAt.residueField p Q.1 q.asIdeal hQ

section Scheme

open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- Characteristic-free comparison on an affine target chart: the image of
`Supp Ω_{X/Y}` is the locus where the finite fibre algebra is not
geometrically reduced over the target residue field. The chart fibre is
`p.Fiber S = κ(p) ⊗_R S`. -/
theorem mem_schemeBranchZeroFull_iff_not_geometricallyReduced_chartFiber
    (g : X ⟶ Y) [IsFinite g] (U : Y.Opens) (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(Y, U)) :
    let V := g ⁻¹ᵁ U
    let φ := g.appLE U V le_rfl
    letI : Algebra Γ(Y, U) Γ(X, V) := φ.hom.toAlgebra
    hU.fromSpec p ∈ schemeBranchZeroFull g ↔
      ¬ Algebra.IsGeometricallyReduced p.asIdeal.ResidueField
          (p.asIdeal.Fiber Γ(X, V)) := by
  let V := g ⁻¹ᵁ U
  let φ := g.appLE U V le_rfl
  letI : Algebra Γ(Y, U) Γ(X, V) := φ.hom.toAlgebra
  have hV : IsAffineOpen V := hU.preimage g
  have : Module.Finite Γ(Y, U) Γ(X, V) := by
    have h := g.finite_app U hU
    rw [Scheme.Hom.app_eq_appLE] at h
    exact h
  have hsq : hV.fromSpec ≫ g = Spec.map φ ≫ hU.fromSpec :=
    (hU.SpecMap_appLE_fromSpec g hV le_rfl).symm
  have hpt : ∀ q : Spec Γ(X, V),
      g (hV.fromSpec q) = hU.fromSpec (Spec.map φ q) := fun q ↦ by
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]
  have hsupp : ∀ q : PrimeSpectrum Γ(X, V),
      hV.fromSpec q ∈ schemeCriticalZeroFull g ↔
        ¬ Algebra.IsUnramifiedAt Γ(Y, U) q.asIdeal := by
    intro q
    have hq : hV.fromSpec q ∈ V := by
      have : hV.fromSpec q ∈ Set.range hV.fromSpec := ⟨q, rfl⟩
      rwa [hV.range_fromSpec] at this
    have hq' : hV.primeIdealOf ⟨_, hq⟩ = q :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hq⟩)
    rw [schemeCriticalZeroFull, mem_schemeDifferentialSupport_iff_chart g
      U hU V hV le_rfl hq,
      hq', ← Set.notMem_compl_iff, ← Algebra.unramifiedLocus_eq_compl_support]
    rfl
  have hlies : ∀ q : PrimeSpectrum Γ(X, V),
      g (hV.fromSpec q) = hU.fromSpec p ↔ q.asIdeal.LiesOver p.asIdeal := by
    intro q
    constructor
    · intro h
      have h3 : Spec.map φ q = p :=
        hU.fromSpec.isOpenEmbedding.injective ((hpt q).symm.trans h)
      exact ⟨(congrArg PrimeSpectrum.asIdeal h3).symm⟩
    · intro h
      have h3 : Spec.map φ q = p := PrimeSpectrum.ext h.over.symm
      exact (hpt q).trans (congrArg hU.fromSpec h3)
  dsimp only
  rw [finiteFiber_isGeometricallyReduced_iff_forall_unramifiedAt
    Γ(Y, U) Γ(X, V) p.asIdeal]
  constructor
  · rintro ⟨x, hx, hgx⟩ h
    have hxV : x ∈ V := by
      have hpU : hU.fromSpec p ∈ (U : Set Y) := by
        rw [← hU.range_fromSpec]
        exact ⟨p, rfl⟩
      change g x ∈ (U : Set Y)
      rw [hgx]
      exact hpU
    obtain ⟨q, rfl⟩ : ∃ q : PrimeSpectrum Γ(X, V), hV.fromSpec q = x :=
      ⟨_, hV.fromSpec_primeIdealOf ⟨x, hxV⟩⟩
    exact (hsupp q).1 hx (h ⟨q.asIdeal, q.isPrime, (hlies q).1 hgx⟩)
  · intro h
    push Not at h
    obtain ⟨⟨q, hq, hlo⟩, hun⟩ := h
    exact ⟨hV.fromSpec ⟨q, hq⟩, (hsupp ⟨q, hq⟩).2 hun,
      (hlies ⟨q, hq⟩).2 hlo⟩

end Scheme

end Pcf.PaperP
