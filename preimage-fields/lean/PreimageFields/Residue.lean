/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.FieldTheory.Fixed

/-!
# Residue fields of points over a closed point

Finite fibres, closedness of points over closed points under finite morphisms, finiteness of
`κ(β)` over `K`, and finiteness of the set of `K`-embeddings (claims.md D-fin).
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- Finite morphisms have finite fibres; here for the iterates of `φ`. -/
theorem finite_fiber (φ : X ⟶ X) [IsFinite φ] (x : X) (n : ℕ) :
    Finite {β : X // (⇑φ)^[n] β = x} := by
  suffices h : ((⇑φ)^[n] ⁻¹' {x}).Finite from h.to_subtype
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp]
    exact φ.finite_preimage ih

/-- Under a finite morphism, a point lying over a closed point is closed: it is clopen in its
fibre (`QuasiFiniteAt.isClopen_singleton_asFiber`), and the fibre is the closed set
`f⁻¹{f x}`. -/
theorem isClosed_singleton_of_isFinite {Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] {x : X}
    (h : IsClosed ({f x} : Set Y)) : IsClosed ({x} : Set X) := by
  have hc := ((f.quasiFiniteAt x).isClopen_singleton_asFiber).isClosed
  have h1 : IsClosed ((f.fiberHomeo (f x)) '' {f.asFiber x}) :=
    (f.fiberHomeo (f x)).isClosedMap _ hc
  rw [Set.image_singleton] at h1
  have h2 : IsClosed (((↑) : f ⁻¹' {f x} → X) '' {f.fiberHomeo (f x) (f.asFiber x)}) :=
    (h.preimage f.continuous).isClosedMap_subtype_val _ h1
  simpa [Scheme.Hom.fiberHomeo_apply, Scheme.Hom.fiberι_asFiber] using h2

/-- A point over a closed point under an iterate of a finite morphism is closed. -/
theorem isClosed_singleton_of_iterate (φ : X ⟶ X) [IsFinite φ] {x : X}
    (hx : IsClosed ({x} : Set X)) {n : ℕ} {β : X} (hβ : (⇑φ)^[n] β = x) :
    IsClosed ({β} : Set X) := by
  induction n generalizing β with
  | zero => simpa [← hβ] using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hβ
    exact isClosed_singleton_of_isFinite φ (ih hβ)

/-- A point over a closed point under an iterate of a finite morphism of a scheme of finite type
over `K` has residue field finite over `K` (claims.md D-fin): the point is closed, so
`Spec κ(β) → X → Spec K` is finite (Jacobson, `isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`). -/
theorem finiteDimensional_residueField
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] {x : X} (hx : IsClosed ({x} : Set X))
    {n : ℕ} {β : X} (hβ : (⇑φ)^[n] β = x) :
    letI := residueAlgebra K X β
    FiniteDimensional K (X.residueField β) := by
  have hcl := isClosed_singleton_of_iterate φ hx hβ
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of K))
  have : LocallyOfFiniteType (X.fromSpecResidueField β) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hcl
  have hf : IsFinite (X.fromSpecResidueField β ≫ (X ↘ Spec (.of K))) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← Spec.map_preimage (X.fromSpecResidueField β ≫ (X ↘ Spec (.of K))),
    IsFinite.SpecMap_iff] at hf
  exact hf

/-- A finite extension has finitely many `K`-embeddings into `K̄`. -/
theorem finite_residueEmbedding {β : X}
    (h : letI := residueAlgebra K X β; FiniteDimensional K (X.residueField β)) :
    Finite (ResidueEmbedding K β) := by
  let := residueAlgebra K X β
  exact Finite.algHom K (X.residueField β) (AlgebraicClosure K)

/-- The image of a `K`-embedding of a finite extension is finite over `K`. -/
theorem finiteDimensional_range {β : X}
    (h : letI := residueAlgebra K X β; FiniteDimensional K (X.residueField β))
    (σ : ResidueEmbedding K β) : FiniteDimensional K σ.range := by
  let := residueAlgebra K X β
  let τ : X.residueField β →ₐ[K] AlgebraicClosure K := σ
  exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField τ).toLinearEquiv

end PreimageFields
