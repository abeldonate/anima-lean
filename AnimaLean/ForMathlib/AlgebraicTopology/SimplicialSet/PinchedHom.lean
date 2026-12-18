import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import AnimaLean.ForMathlib.AlgebraicTopology.SimplexCategory.Basic

universe u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace SSet

variable (X : SSet.{u}) (x y : X _⦋0⦌)

/-- The `n`-simplex of `X` which is constant at the vertex `x`. -/
abbrev constSimplex (n : ℕ) : X _⦋n⦌ := X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x

lemma map_constSimplex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    X.map f.op (X.constSimplex x n) = X.constSimplex x m := by
  rw [constSimplex, ← Functor.map_comp_apply, ← op_comp]
  congr 3

/-- **The left-pinched morphism space** `Hom^L_X(x, y)` (Kerodon Construction 4.6.5.1): the fiber
`X_{x/} ×_X {y}` of the slice over `y`. Its `n`-simplices are the `(n + 1)`-simplices
`σ : Δ⁰ ⋆ Δⁿ = Δⁿ⁺¹ → X` with `σ(0) = x` and `σ|_{{1, …, n + 1}}` the constant `n`-simplex at
`y`. A simplicial operator `f : [m] → [n]` acts by `id_{[0]} ⋆ f` (`SimplexCategory.consMap`). -/
@[kerodon 01KX]
def homL : SSet.{u} where
  obj n := {σ : X _⦋n.unop.len + 1⦌ //
    X.map (SimplexCategory.const ⦋0⦌ _ 0).op σ = x ∧ X.map (δ 0).op σ = X.constSimplex y n.unop.len}
  map f := TypeCat.ofHom fun σ ↦ ⟨X.map (consMap (f.unop : ⦋_⦌ ⟶ ⦋_⦌)).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp, const_comp_consMap]
    exact σ.2.1, by
    rw [← Functor.map_comp_apply, ← op_comp, δ_zero_comp_consMap, op_comp,
      Functor.map_comp_apply, σ.2.2, map_constSimplex]⟩
  map_id n := by
    ext σ
    change X.map (consMap (𝟙 _)).op σ.1 = σ.1
    rw [consMap_id, op_id, Functor.map_id_apply]
  map_comp f g := by
    ext σ
    change X.map (consMap (g.unop ≫ f.unop : ⦋_⦌ ⟶ ⦋_⦌)).op σ.1 = _
    rw [consMap_comp, op_comp, Functor.map_comp_apply]
    rfl

/-- **The right-pinched morphism space** `Hom^R_X(x, y)` (Kerodon Construction 4.6.5.1): the fiber
`{x} ×_X X_{/y}`. Its `n`-simplices are the `(n + 1)`-simplices `σ : Δⁿ ⋆ Δ⁰ = Δⁿ⁺¹ → X` with
`σ(n + 1) = y` and `σ|_{{0, …, n}}` the constant `n`-simplex at `x`. -/
@[kerodon 01KX]
def homR : SSet.{u} where
  obj n := {σ : X _⦋n.unop.len + 1⦌ //
    X.map (SimplexCategory.const ⦋0⦌ _ (Fin.last _)).op σ = y ∧
      X.map (δ (Fin.last _)).op σ = X.constSimplex x n.unop.len}
  map f := TypeCat.ofHom fun σ ↦ ⟨X.map (snocMap (f.unop : ⦋_⦌ ⟶ ⦋_⦌)).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp, const_comp_snocMap]
    exact σ.2.1, by
    rw [← Functor.map_comp_apply, ← op_comp, δ_last_comp_snocMap, op_comp,
      Functor.map_comp_apply, σ.2.2, map_constSimplex]⟩
  map_id n := by
    ext σ
    change X.map (snocMap (𝟙 _)).op σ.1 = σ.1
    rw [snocMap_id, op_id, Functor.map_id_apply]
  map_comp f g := by
    ext σ
    change X.map (snocMap (g.unop ≫ f.unop : ⦋_⦌ ⟶ ⦋_⦌)).op σ.1 = _
    rw [snocMap_comp, op_comp, Functor.map_comp_apply]
    rfl

end SSet
