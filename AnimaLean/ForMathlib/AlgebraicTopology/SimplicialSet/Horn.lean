import Mathlib.AlgebraicTopology.SimplicialSet.Horn

universe v u

open CategoryTheory Simplicial

namespace SSet

/-- An `m`-simplex of `Δ¹` lies in the horn `Λ[1, b]` iff it is constant with value `b`. -/
lemma mem_horn_one_iff.{w} (b : Fin 2) {m : SimplexCategoryᵒᵖ}
    (x : (stdSimplex.{w}.obj ⦋1⦌).obj m) :
    x ∈ (horn.{w} 1 b).obj m ↔ ∀ t, stdSimplex.asOrderHom x t = b := by
  rw [mem_horn_iff, Ne, Set.eq_univ_iff_forall]
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_forall, not_or, not_exists]
  exact ⟨fun ⟨c, hc, hcb⟩ t ↦ by grind, fun h ↦ ⟨b.rev, fun t ↦ by grind, by grind⟩⟩

/-- The standard simplex in a bigger universe is the universe lift of the standard simplex. -/
def stdSimplexULiftIso (n : SimplexCategory) :
    (uliftFunctor.obj (stdSimplex.{v}.obj n) : SSet.{max v u}) ≅ stdSimplex.{max v u}.obj n :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm))) fun _ ↦ rfl

/-- The horn in a bigger universe is the universe lift of the horn. -/
def hornULiftIso (n : ℕ) (i : Fin (n + 1)) :
    (uliftFunctor.obj (Λ[n, i] : SSet.{v}) : SSet.{max v u}) ≅ (Λ[n, i] : SSet.{max v u}) :=
  NatIso.ofComponents (fun m ↦ Equiv.toIso
    { toFun x := ⟨(stdSimplexULiftIso.{v, u} ⦋n⦌).hom.app m ⟨x.down.1⟩, x.down.2⟩
      invFun y := ⟨⟨((stdSimplexULiftIso.{v, u} ⦋n⦌).inv.app m y.1).down, y.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

lemma hornULiftIso_hom_ι (n : ℕ) (i : Fin (n + 1)) :
    (hornULiftIso.{v, u} n i).hom ≫ Λ[n, i].ι =
      uliftFunctor.map Λ[n, i].ι ≫ (stdSimplexULiftIso.{v, u} ⦋n⦌).hom := by
  ext
  rfl

end SSet
