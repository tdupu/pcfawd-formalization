/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import PreimageFields.Defs
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Objects of the arithmetic part of the proof of `thm:ramification`

`latex/preimage-fields.tex`, l.442–536. For `φ : X → X`, a curve `j : V = Spec C → X` and
`t ∈ C` cutting out the point `a`:

* `iterHom φ n` — the iterate `φⁿ` as a morphism of schemes;
* `curveW φ j t n` — `Wₙ = X ×_{φⁿ, X, j} (V ∖ {a})`, with `V ∖ {a} = Spec C[1/t]`;
* `curveWHom φ j t n : Wₙ → V`;
* `curveVt φ j t n` — the normalization `Ṽₙ` of `V` in `Wₙ`, and `curveVtHom : Ṽₙ → V`;
* `curveVtOver` — `Ṽₙ` as a scheme over `Spec K` through `V`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PreimageFields

variable {X : Scheme.{u}}

/-- The iterate `φⁿ` as a morphism of schemes. -/
def iterHom (φ : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => φ ≫ iterHom φ n

theorem iterHom_apply (φ : X ⟶ X) (n : ℕ) (x : X) : iterHom φ n x = (⇑φ)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    rfl

theorem isFinite_iterHom (φ : X ⟶ X) [IsFinite φ] : ∀ n, IsFinite (iterHom φ n)
  | 0 => by dsimp [iterHom]; infer_instance
  | n + 1 => by
    have := isFinite_iterHom φ n
    dsimp [iterHom]
    infer_instance

instance (φ : X ⟶ X) [IsFinite φ] (n : ℕ) : IsFinite (iterHom φ n) := isFinite_iterHom φ n

variable {C : Type u} [CommRing C]

/-- The punctured curve `V ∖ {a} = Spec C[1/t] → V = Spec C`. -/
noncomputable def puncturedCurve (t : C) : Spec (.of (Localization.Away t)) ⟶ Spec (.of C) :=
  Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away t)))

/-- `Wₙ = X ×_{φⁿ, X, j} (V ∖ {a})`. -/
noncomputable def curveW (φ : X ⟶ X) (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) : Scheme.{u} :=
  pullback (iterHom φ n) (puncturedCurve t ≫ j)

/-- The structure map `Wₙ → V`. -/
noncomputable def curveWHom (φ : X ⟶ X) (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) :
    curveW φ j t n ⟶ Spec (.of C) :=
  pullback.snd _ _ ≫ puncturedCurve t

instance (φ : X ⟶ X) [IsFinite φ] (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) :
    QuasiCompact (curveWHom φ j t n) := by
  have h1 : IsAffineHom (pullback.snd (iterHom φ n) (puncturedCurve t ≫ j)) := inferInstance
  have h2 : IsAffineHom (puncturedCurve t) := by dsimp [puncturedCurve]; infer_instance
  have : IsAffineHom (curveWHom φ j t n) :=
    show IsAffineHom (pullback.snd (iterHom φ n) (puncturedCurve t ≫ j) ≫ puncturedCurve t) from
      inferInstance
  infer_instance

instance (φ : X ⟶ X) [IsFinite φ] (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) :
    QuasiSeparated (curveWHom φ j t n) := by
  have h1 : IsAffineHom (pullback.snd (iterHom φ n) (puncturedCurve t ≫ j)) := inferInstance
  have h2 : IsAffineHom (puncturedCurve t) := by dsimp [puncturedCurve]; infer_instance
  have : IsAffineHom (curveWHom φ j t n) :=
    show IsAffineHom (pullback.snd (iterHom φ n) (puncturedCurve t ≫ j) ≫ puncturedCurve t) from
      inferInstance
  infer_instance

/-- `Ṽₙ`: the normalization of `V` in `Wₙ`. -/
noncomputable def curveVt (φ : X ⟶ X) [IsFinite φ] (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) :
    Scheme.{u} :=
  (curveWHom φ j t n).normalization

/-- `Ṽₙ → V`. -/
noncomputable def curveVtHom (φ : X ⟶ X) [IsFinite φ] (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) :
    curveVt φ j t n ⟶ Spec (.of C) :=
  (curveWHom φ j t n).fromNormalization

/-- `Ṽₙ` as a scheme over `Spec K`, through `V = Spec C`. -/
@[instance_reducible]
noncomputable def curveVtOver (K : Type u) [Field K] [Algebra K C] (φ : X ⟶ X) [IsFinite φ]
    (j : Spec (.of C) ⟶ X) (t : C) (n : ℕ) : (curveVt φ j t n).Over (Spec (.of K)) :=
  ⟨curveVtHom φ j t n ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))⟩

end PreimageFields
