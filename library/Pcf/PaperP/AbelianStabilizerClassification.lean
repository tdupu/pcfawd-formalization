/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Set.Prod

/-!
# Classification of the stabilizer in `E × S`

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, lines 1156–1160:
the identity component `T` of `Stab(D)` has dimension two. If `T` projected
onto `E`, the identity component of its kernel in `S` would be an elliptic
curve, contrary to simplicity of `S`. Thus `T = {0} × S`, and `D`, being a
translate of `T`, has the form `{e} × S`.

This module proves the deduction with dimensions abstracted. A dimension
function on subgroups of each factor is given, together with these explicit
geometric inputs: additivity along `T → E` with kernel `T ∩ ({0} × S)`,
`dim E = 1`, a dimension-zero connected subgroup of `E` is trivial, `S` has
no one-dimensional connected subgroup (simplicity), and a two-dimensional
connected subgroup of `S` is all of `S`. Constructing these dimension
functions for actual abelian varieties remains open.
-/

@[expose] public section

namespace Pcf.PaperP.AbelianStabilizerClassification

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The kernel of `T → A`, viewed as a subgroup of `B`. -/
def kernelInSecond (T : AddSubgroup (A × B)) : AddSubgroup B :=
  T.comap (AddMonoidHom.inr A B)

/-- Source lines 1156–1160 with dimensions abstracted: a two-dimensional
connected stabilizer of a divisor in `E × S` is `{0} × S`. -/
theorem eq_bot_prod_top (T : AddSubgroup (A × B))
    (dA : AddSubgroup A → ℕ) (dB : AddSubgroup B → ℕ)
    (hT : dA (T.map (AddMonoidHom.fst A B)) + dB (kernelInSecond T) = 2)
    (hA : ∀ U, dA U ≤ 1)
    (hA0 : ∀ U, dA U = 0 → U = ⊥)
    (hsimple : ∀ U, dB U ≠ 1)
    (hB2 : ∀ U, dB U = 2 → U = ⊤) :
    T = (⊥ : AddSubgroup A).prod ⊤ := by
  have himA := hA (T.map (AddMonoidHom.fst A B))
  have hdA : dA (T.map (AddMonoidHom.fst A B)) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp himA with h | h
    · exact h
    · exact absurd (by omega) (hsimple (kernelInSecond T))
  have him : T.map (AddMonoidHom.fst A B) = ⊥ := hA0 _ hdA
  have hker : kernelInSecond T = ⊤ := hB2 _ (by omega)
  ext ⟨a, b⟩
  simp only [AddSubgroup.mem_prod, AddSubgroup.mem_bot, AddSubgroup.mem_top, and_true]
  constructor
  · intro hx
    have : a ∈ T.map (AddMonoidHom.fst A B) := ⟨(a, b), hx, rfl⟩
    rwa [him, AddSubgroup.mem_bot] at this
  · rintro rfl
    have : b ∈ kernelInSecond T := hker ▸ AddSubgroup.mem_top b
    exact this

/-- A translate of `{0} × S` by `(e, s)` is the vertical fibre `{e} × S`. -/
theorem translate_bot_prod_top (x : A × B) :
    (fun y => x + y) '' ((⊥ : AddSubgroup A).prod (⊤ : AddSubgroup B) : Set (A × B)) =
      {x.1} ×ˢ Set.univ := by
  ext ⟨a, b⟩
  simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
    AddSubgroup.mem_top, and_true, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ]
  constructor
  · rintro ⟨⟨c, d⟩, hc, h⟩
    simp only at hc
    subst hc
    have := congrArg Prod.fst h
    simpa using this.symm
  · rintro rfl
    exact ⟨(0, b - x.2), rfl, by ext <;> simp⟩

/-- Combined source conclusion: a divisor that is a translate of its
two-dimensional connected stabilizer is a vertical fibre `{e} × S`. -/
theorem translate_eq_vertical (T : AddSubgroup (A × B))
    (dA : AddSubgroup A → ℕ) (dB : AddSubgroup B → ℕ)
    (hT : dA (T.map (AddMonoidHom.fst A B)) + dB (kernelInSecond T) = 2)
    (hA : ∀ U, dA U ≤ 1)
    (hA0 : ∀ U, dA U = 0 → U = ⊥)
    (hsimple : ∀ U, dB U ≠ 1)
    (hB2 : ∀ U, dB U = 2 → U = ⊤)
    (D : Set (A × B)) (x : A × B) (hD : D = (fun y => x + y) '' (T : Set (A × B))) :
    ∃ e : A, D = {e} ×ˢ Set.univ := by
  refine ⟨x.1, ?_⟩
  rw [hD, eq_bot_prod_top T dA dB hT hA hA0 hsimple hB2, translate_bot_prod_top]

end Pcf.PaperP.AbelianStabilizerClassification
