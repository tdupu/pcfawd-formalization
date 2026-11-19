/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Pcf.Examples.PaperP.CuspOriginalFibre
public import Pcf.Examples.CharZeroPaperConeBranch
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The coordinate ring of `C × N × W` in `ex:six-loci` (`paper-p.tex`)

The three displayed coordinate rings
`𝒪(C) = k[x,y]/(y² - x³)`, `𝒪(N) = k[x,y]/(y² - x²(x+1))`, `𝒪(W) = k[p,q,r]/(pr - q²)`,
their tensor product `𝒪(C × N × W) = 𝒪(C) ⊗ 𝒪(N) ⊗ 𝒪(W)`, and the pullback
`g^* : 𝒪(C × N × W) → k[t,s,u,v]` of `g = g₁ × g₂ × g₃`. In characteristic zero `g^*` is
injective (`gPres_injective`): each factor map is injective (cusp and cone from the repository,
node below), tensor products of injective maps over a field are injective, and
`k[t] ⊗ k[s] ⊗ k[u,v] → k[t,s,u,v]` has an explicit left inverse.
-/

@[expose] public section

universe u

open MvPolynomial
open scoped TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace Pcf.PaperP.SixLoci

variable (k : Type u) [Field k]

/-- `𝒪(C) = k[x,y]/(y² - x³)` (variable `0` is `x`, `1` is `y`). -/
abbrev CuspCoord : Type u := MvPolynomial (Fin 2) k ⧸ Examples.Cusp.cuspIdeal k

/-- The node relation `y² - x²(x + 1)` (variable `0` is `x`, `1` is `y`). -/
def nodeRelation : MvPolynomial (Fin 2) k := X 1 ^ 2 - X 0 ^ 2 * (X 0 + 1)

/-- `𝒪(N) = k[x,y]/(y² - x²(x + 1))`. -/
abbrev NodeCoord : Type u := MvPolynomial (Fin 2) k ⧸ Ideal.span {nodeRelation k}

/-- `𝒪(W) = k[p,q,r]/(pr - q²)` (variables `0, 1, 2` are `p, q, r`). -/
abbrev ConeCoord : Type u := MvPolynomial (Fin 3) k ⧸ Examples.Cusp.coneIdeal k

/-- `𝒪(C × N × W) = 𝒪(C) ⊗ 𝒪(N) ⊗ 𝒪(W)`. -/
abbrev ProdCoord : Type u := CuspCoord k ⊗[k] (NodeCoord k ⊗[k] ConeCoord k)

instance : CommRing (ProdCoord k) :=
  inferInstanceAs (CommRing (CuspCoord k ⊗[k] (NodeCoord k ⊗[k] ConeCoord k)))

instance : Algebra k (ProdCoord k) :=
  inferInstanceAs (Algebra k (CuspCoord k ⊗[k] (NodeCoord k ⊗[k] ConeCoord k)))

/-! ### The node factor -/

/-- The normalization parameter of the node, `x ↦ s² - 1`, `y ↦ s³ - s`. -/
def nodeParam : NodeCoord k →ₐ[k] Polynomial k :=
  Ideal.Quotient.liftₐ _ (aeval ![Polynomial.X ^ 2 - 1, Polynomial.X ^ 3 - Polynomial.X]) <| by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have : aeval ![(Polynomial.X : Polynomial k) ^ 2 - 1, Polynomial.X ^ 3 - Polynomial.X]
        (nodeRelation k) = 0 := by
      simp [nodeRelation]; ring
    rw [map_mul, this, mul_zero]

theorem nodeParam_mk (F : MvPolynomial (Fin 2) k) :
    nodeParam k (Ideal.Quotient.mk _ F) =
      aeval ![Polynomial.X ^ 2 - 1, Polynomial.X ^ 3 - Polynomial.X] F := rfl

/-- Every polynomial is congruent to `e(x) + y·v(x)` modulo the node relation. -/
theorem exists_reduce_node (F : MvPolynomial (Fin 2) k) :
    ∃ e v : Polynomial k, F - (Polynomial.aeval (X 0) e +
      X 1 * Polynomial.aeval (X 0) v) ∈ Ideal.span {nodeRelation k} := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨c, d, hq⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨e, v, hp⟩ := hp
    have h1 := Ideal.mul_mem_right (X i) _ hp
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at h1 ⊢
    · refine ⟨e * Polynomial.X, v * Polynomial.X, ?_⟩
      convert h1 using 1
      simp only [map_mul, Polynomial.aeval_X]
      ring
    · refine ⟨v * (Polynomial.X ^ 2 * (Polynomial.X + 1)), e, ?_⟩
      have h2 : Polynomial.aeval (X 0) v * nodeRelation k ∈
          Ideal.span {nodeRelation k} := Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      convert Ideal.add_mem _ h1 h2 using 1
      simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, map_one, nodeRelation]
      ring

theorem nodeParam_aeval (e : Polynomial k) :
    aeval ![Polynomial.X ^ 2 - 1, Polynomial.X ^ 3 - Polynomial.X]
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) e) =
        e.comp (Polynomial.X ^ 2 - 1) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.comp_eq_aeval]
  simp

theorem comp_X_sq_sub_one_eq_zero {e : Polynomial k} (h : e.comp (Polynomial.X ^ 2 - 1) = 0) :
    e = 0 := by
  rcases Polynomial.comp_eq_zero_iff.mp h with h | ⟨-, h⟩
  · exact h
  · have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C] at h0 h1
    norm_num at h0 h1

variable [CharZero k]

/-- The node coordinate ring embeds in `k[s]`. -/
theorem nodeParam_injective : Function.Injective (nodeParam k) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨e, v, hev⟩ := exists_reduce_node k F
  have hF : Ideal.Quotient.mk (Ideal.span {nodeRelation k}) F =
      Ideal.Quotient.mk _ (Polynomial.aeval (X 0) e + X 1 * Polynomial.aeval (X 0) v) :=
    Ideal.Quotient.eq.mpr hev
  rw [hF] at hr ⊢
  rw [nodeParam_mk] at hr
  simp only [map_add, map_mul, nodeParam_aeval, aeval_X, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hr
  have hσ0 := congrArg (fun p : Polynomial k => p.comp (-Polynomial.X)) hr
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.comp_assoc, neg_sq, Polynomial.zero_comp,
    Polynomial.one_comp] at hσ0
  have h2E : (2 : Polynomial k) * e.comp (Polynomial.X ^ 2 - 1) = 0 := by
    linear_combination hr + hσ0
  have hE0 : e.comp (Polynomial.X ^ 2 - 1) = 0 := by
    rcases mul_eq_zero.mp h2E with h | h
    · exact absurd h (by
        rw [show (2 : Polynomial k) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
        exact Polynomial.C_ne_zero.mpr two_ne_zero)
    · exact h
  have hO0 : (Polynomial.X ^ 3 - Polynomial.X) * v.comp (Polynomial.X ^ 2 - 1) = 0 := by
    rw [← hr, hE0, zero_add]
  have hne : (Polynomial.X ^ 3 - Polynomial.X : Polynomial k) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 2) h
    norm_num at this
  have hv : v.comp (Polynomial.X ^ 2 - 1) = 0 := (mul_eq_zero.mp hO0).resolve_left hne
  simp [comp_X_sq_sub_one_eq_zero k hE0, comp_X_sq_sub_one_eq_zero k hv]

/-! ### The pullback `g^*` on the tensor-product presentation -/

/-- `k[t] ⊗ k[s] ⊗ k[u,v]`. -/
abbrev ParamProd : Type u := Polynomial k ⊗[k] (Polynomial k ⊗[k] MvPolynomial (Fin 2) k)

/-- Multiplication `k[t] ⊗ k[s] ⊗ k[u,v] → k[t,s,u,v]`. -/
def mulParam : ParamProd k →ₐ[k] MvPolynomial (Fin 4) k :=
  Algebra.TensorProduct.productMap (Polynomial.aeval (X 0))
    (Algebra.TensorProduct.productMap (Polynomial.aeval (X 1)) (aeval ![X 2, X 3]))

/-- The inverse of `mulParam`. -/
def splitParam : MvPolynomial (Fin 4) k →ₐ[k] ParamProd k :=
  aeval ![Polynomial.X ⊗ₜ 1, 1 ⊗ₜ (Polynomial.X ⊗ₜ 1), 1 ⊗ₜ (1 ⊗ₜ X 0), 1 ⊗ₜ (1 ⊗ₜ X 1)]

theorem splitParam_mulParam : (splitParam k).comp (mulParam k) = AlgHom.id k _ := by
  ext
  · simp [splitParam, mulParam]
  · simp [splitParam, mulParam]
  · rename_i i
    fin_cases i <;> simp [splitParam, mulParam]

theorem mulParam_injective : Function.Injective (mulParam k) :=
  Function.LeftInverse.injective (g := splitParam k) fun x ↦
    congrArg (fun f : ParamProd k →ₐ[k] ParamProd k ↦ f x) (splitParam_mulParam k)

/-- `g₁^* : 𝒪(C) → k[t,s,u,v]`, `x ↦ t²`, `y ↦ t³`. -/
def cuspPull : CuspCoord k →ₐ[k] MvPolynomial (Fin 4) k :=
  Ideal.Quotient.liftₐ _ (aeval ![X 0 ^ 2, X 0 ^ 3]) <| by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    simp only [map_sub, map_pow, aeval_X]
    simp
    ring

/-- `g₂^* : 𝒪(N) → k[t,s,u,v]`, `x ↦ s² - 1`, `y ↦ s³ - s`. -/
def nodePull : NodeCoord k →ₐ[k] MvPolynomial (Fin 4) k :=
  Ideal.Quotient.liftₐ _ (aeval ![X 1 ^ 2 - 1, X 1 ^ 3 - X 1]) <| by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    simp [nodeRelation]
    ring

/-- `g₃^* : 𝒪(W) → k[t,s,u,v]`, `p ↦ u²`, `q ↦ uv`, `r ↦ v²`. -/
def conePull : ConeCoord k →ₐ[k] MvPolynomial (Fin 4) k :=
  Ideal.Quotient.liftₐ _ (aeval ![X 2 ^ 2, X 2 * X 3, X 3 ^ 2]) <| by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    simp
    ring

theorem cuspPull_mk (F : MvPolynomial (Fin 2) k) :
    cuspPull k (Ideal.Quotient.mk _ F) = aeval ![X 0 ^ 2, X 0 ^ 3] F := rfl

theorem nodePull_mk (F : MvPolynomial (Fin 2) k) :
    nodePull k (Ideal.Quotient.mk _ F) = aeval ![X 1 ^ 2 - 1, X 1 ^ 3 - X 1] F := rfl

theorem conePull_mk (F : MvPolynomial (Fin 3) k) :
    conePull k (Ideal.Quotient.mk _ F) = aeval ![X 2 ^ 2, X 2 * X 3, X 3 ^ 2] F := rfl

theorem cuspParam_mk (F : MvPolynomial (Fin 2) k) :
    Examples.Cusp.cuspParam k (Ideal.Quotient.mk _ F) =
      aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] F := rfl

theorem coneParam_mk (F : MvPolynomial (Fin 3) k) :
    Examples.Cusp.coneParam k (Ideal.Quotient.mk _ F) =
      aeval (Examples.Cusp.coneMap k) F := rfl

/-- `g^* = g₁^* ⊗ g₂^* ⊗ g₃^* : 𝒪(C) ⊗ 𝒪(N) ⊗ 𝒪(W) → k[t,s,u,v]`. -/
def gPres : ProdCoord k →ₐ[k] MvPolynomial (Fin 4) k :=
  Algebra.TensorProduct.productMap (cuspPull k)
    (Algebra.TensorProduct.productMap (nodePull k) (conePull k))

theorem gPres_eq_comp :
    gPres k = (mulParam k).comp (Algebra.TensorProduct.map (Examples.Cusp.cuspParam k)
      (Algebra.TensorProduct.map (nodeParam k) (Examples.Cusp.coneParam k))) := by
  refine Algebra.TensorProduct.ext ?_ (Algebra.TensorProduct.ext ?_ ?_) <;>
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [gPres, mulParam, cuspPull_mk, nodePull_mk, conePull_mk, nodeParam_mk,
      cuspParam_mk, coneParam_mk, Examples.Cusp.coneMap]

/-- **`g^*` is injective**: `𝒪(C × N × W) → k[t,s,u,v]`. -/
theorem gPres_injective : Function.Injective (gPres k) := by
  rw [gPres_eq_comp]
  refine (mulParam_injective k).comp ?_
  have : Module.Flat k (NodeCoord k ⊗[k] ConeCoord k) := Module.Flat.of_free
  refine TensorProduct.map_injective_of_flat_flat (Examples.Cusp.cuspParam k).toLinearMap
    (Algebra.TensorProduct.map (nodeParam k) (Examples.Cusp.coneParam k)).toLinearMap
    (Examples.PaperP.CuspOriginalFibre.cuspParam_injective k) ?_
  exact TensorProduct.map_injective_of_flat_flat (nodeParam k).toLinearMap
    (Examples.Cusp.coneParam k).toLinearMap (nodeParam_injective k)
    (Examples.CharZeroPaperConeBranch.coneParam_injective k)

end Pcf.PaperP.SixLoci
