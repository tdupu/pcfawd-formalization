/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.PaperP.AbelianProductMorphisms
public import Pcf.PaperP.AbelianTorsionFinite

/-!
# Torsion of a product group scheme

For `paper-p.tex`, Example `ex:periodic-curve-no-divisor`, the proof uses
that `X[m]` has `m⁶` points for `X = E × S`. This module proves the
multiplicativity step: the rational `2^r`-torsion of a product of group
objects is the product of the factor torsion groups, so `m²` points on
`E[m]` and `m⁴` on `S[m]` give `m⁶` points on `X[m]`. The factor counts
themselves remain explicit inputs.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Pcf.PaperP.AbelianProductTorsion

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Generalized points of a product monoid object are pairs of generalized
points, as monoids. -/
def homProdMulEquiv (X M N : C) [MonObj M] [MonObj N] :
    (X ⟶ M ⊗ N) ≃* (X ⟶ M) × (X ⟶ N) where
  toFun f := (f ≫ fst M N, f ≫ snd M N)
  invFun p := lift p.1 p.2
  left_inv f := by ext <;> simp
  right_inv p := by simp
  map_mul' f g := by
    simp only [Prod.mk_mul_mk, MonObj.mul_comp]

/-- The `n`-th power kernel of a product of commutative monoids is the
product of the kernels. -/
def powKerProdEquiv {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    (powMonoidHom (α := A × B) n).ker ≃ (powMonoidHom (α := A) n).ker ×
      (powMonoidHom (α := B) n).ker where
  toFun x := (⟨x.1.1, by
      have := x.2; simp only [MonoidHom.mem_ker, powMonoidHom_apply] at this ⊢
      exact congrArg Prod.fst this⟩, ⟨x.1.2, by
      have := x.2; simp only [MonoidHom.mem_ker, powMonoidHom_apply] at this ⊢
      exact congrArg Prod.snd this⟩)
  invFun p := ⟨(p.1.1, p.2.1), by
      have h1 := p.1.2; have h2 := p.2.2
      simp only [MonoidHom.mem_ker, powMonoidHom_apply] at h1 h2 ⊢
      simp [Prod.pow_mk, h1, h2]⟩
  left_inv x := rfl
  right_inv p := rfl

/-- Cardinality of `n`-power torsion is multiplicative on products of
commutative monoids. -/
theorem card_powKer_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    Nat.card (powMonoidHom (α := A × B) n).ker =
      Nat.card (powMonoidHom (α := A) n).ker *
        Nat.card (powMonoidHom (α := B) n).ker := by
  rw [Nat.card_congr (powKerProdEquiv n), Nat.card_prod]

/-- Kernels of `n`-th powers correspond under a monoid isomorphism. -/
def powKerCongr {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) (n : ℕ) :
    (powMonoidHom (α := A) n).ker ≃ (powMonoidHom (α := B) n).ker where
  toFun x := ⟨e x.1, by
      have := x.2; simp only [MonoidHom.mem_ker, powMonoidHom_apply] at this ⊢
      rw [← map_pow, this, map_one]⟩
  invFun y := ⟨e.symm y.1, by
      have := y.2; simp only [MonoidHom.mem_ker, powMonoidHom_apply] at this ⊢
      rw [← map_pow, this, map_one]⟩
  left_inv x := by simp
  right_inv y := by simp

variable (X M N : C) [GrpObj M] [GrpObj N] [IsCommMonObj M] [IsCommMonObj N]

/-- The product of two commutative monoid objects is commutative (braided
cartesian setting). -/
theorem isCommMonObj_tensor : IsCommMonObj (M ⊗ N) := by
  constructor
  apply CartesianMonoidalCategory.hom_ext
  · simp only [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.mul_comp,
      braiding_hom_fst, braiding_hom_snd]
    rw [mul_comm]
  · simp only [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.mul_comp,
      braiding_hom_fst, braiding_hom_snd]
    rw [mul_comm]

attribute [local instance] isCommMonObj_tensor

/-- The `n`-power torsion of generalized points of `M ⊗ N` has cardinality
the product of the factor torsion cardinalities. -/
theorem card_powKer_tensor (n : ℕ) :
    Nat.card (powMonoidHom (α := X ⟶ M ⊗ N) n).ker =
      Nat.card (powMonoidHom (α := X ⟶ M) n).ker *
        Nat.card (powMonoidHom (α := X ⟶ N) n).ker := by
  rw [Nat.card_congr (powKerCongr (homProdMulEquiv X M N) n), card_powKer_prod]

/-- Source step `X[m] = m⁶` for `X = E × S`: if the factor torsion groups
have `m²` and `m⁴` elements, the product torsion group has `m⁶`. -/
theorem card_powKer_tensor_eq_pow_six (n m : ℕ)
    (hM : Nat.card (powMonoidHom (α := X ⟶ M) n).ker = m ^ 2)
    (hN : Nat.card (powMonoidHom (α := X ⟶ N) n).ker = m ^ 4) :
    Nat.card (powMonoidHom (α := X ⟶ M ⊗ N) n).ker = m ^ 6 := by
  rw [card_powKer_tensor, hM, hN]; ring

section Scheme

open AlgebraicGeometry

variable (k : Type u) [Field k] [IsAlgClosed k]
variable (G H : Over (Spec (.of k))) [GrpObj G] [GrpObj H]
variable [IsCommMonObj G] [IsCommMonObj H]
variable [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
variable [IsProper G.hom] [IsProper H.hom]
variable [IsFinite (AbelianDouble.doubleMap k G).left]
variable [IsFinite (AbelianDouble.doubleMap k H).left]

/-- Source lines 1149–1152 for `X = E × S`, with factor torsion counts as
explicit inputs: if `G[2^r]` has `m²` and `H[2^r]` has `m⁴` rational points
and the torsion orbit of `D` has `m²` translates, then the stabilizer of
`D` in `(G ⊗ H)[2^r]` has `m⁴` elements. -/
theorem card_torsion_stabilizer_product (r m : ℕ) (hm : 0 < m)
    (D : Set (G ⊗ H).left)
    (hG : Nat.card (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ G) (2 ^ r)).ker = m ^ 2)
    (hH : Nat.card (powMonoidHom
      (α := 𝟙_ (Over (Spec (.of k))) ⟶ H) (2 ^ r)).ker = m ^ 4)
    (hOrbit :
      letI : MulAction
        (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ H) (2 ^ r)).ker
        (Set (G ⊗ H).left) := AbelianTorsionAction.torsionSetAction k (G ⊗ H) r
      Nat.card (MulAction.orbit
        (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ H) (2 ^ r)).ker D) =
          m ^ 2) :
    letI : MulAction
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ H) (2 ^ r)).ker
      (Set (G ⊗ H).left) := AbelianTorsionAction.torsionSetAction k (G ⊗ H) r
    Nat.card (MulAction.stabilizer
      (powMonoidHom (α := 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ H) (2 ^ r)).ker D) =
        m ^ 4 := by
  letI : IsProper (G ⊗ H).hom := AbelianProductMorphisms.isProper_product G H
  letI : IsFinite (AbelianDouble.doubleMap k (G ⊗ H)).left :=
    AbelianProductMorphisms.isFinite_doubleMap_product k G H
  letI : LocallyOfFiniteType (G ⊗ H).hom := inferInstance
  exact AbelianTorsionFinite.card_torsion_stabilizer_of_finite_double k (G ⊗ H) r m hm D
    (card_powKer_tensor_eq_pow_six _ G H _ m hG hH) hOrbit

end Scheme

end Pcf.PaperP.AbelianProductTorsion
