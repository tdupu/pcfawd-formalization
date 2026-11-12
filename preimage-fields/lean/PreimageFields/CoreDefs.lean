/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Pcf.Palomar.Statement
public import Pcf.Bounding.SchemeExtraction
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# The predicates `CoreConclusion` and `NormalCore` of the geometric core of `thm:ramification`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace PreimageFields

variable (R : Type u) {K : Type u} [CommRing R] [Field K] [Algebra R K]

/-- The conclusion of the geometric core for `φ : X → X` at `x`. -/
def CoreConclusion {X : Scheme.{u}} [X.Over (Spec (.of K))] (φ : X ⟶ X) (x : X) : Prop :=
  ∃ S : Set (Ideal R), S.Finite ∧ ∀ (n : ℕ) (β : X), (⇑φ)^[n] β = x →
    ∃ σ : ResidueEmbedding K β, IsUnramifiedOutside R (L := σ.range) S

/-- The hypotheses of `thm:ramification` on `(X, φ, x)`, with `X` normal. -/
def NormalCore (K : Type u) [Field K] [Algebra R K] : Prop :=
  ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] [Pcf.IsNormalScheme X]
    [IsSeparated (X ↘ Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))]
    (φ : X ⟶ X) [IsFinite φ] [Surjective φ] [φ.IsOver (Spec (.of K))],
    Pcf.Palomar.IsNormalizedPCF φ → ∀ x : X, IsClosed ({x} : Set X) →
      CoreConclusion R (K := K) φ x

end PreimageFields
