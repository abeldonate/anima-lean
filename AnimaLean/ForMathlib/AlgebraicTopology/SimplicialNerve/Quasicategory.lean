import Mathlib.AlgebraicTopology.Quasicategory.Basic
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialCategory.LocallyKan
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve.HornPathIso

universe v u

open CategoryTheory Simplicial SimplicialCategory SimplicialNerve

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace SimplicialNerve

/-- **Horn filling for `N^hc(C)` is an extension problem for simplicial functors.** If every
simplicial functor `Path[Λⁿ⁺²ᵢ] ⥤ C` (`0 < i < n + 2`) extends along
`Path[Λⁿ⁺²ᵢ] ⥤ Path[Δⁿ⁺²]`, then `N^hc(C)` is a quasicategory. This is the first step of Kerodon's
proof of Theorem 2.4.5.1, via the bijection `SSet.Thickening.homEquiv` and its naturality
(`SSet.Thickening.exists_extension_iff`). The horns of `N^hc(C) : SSet.{max u v}` are compared
with the horns in `SSet.{v}` by the universe lifts `hornULiftIso`, `stdSimplexULiftIso`. -/
theorem quasicategory_of_exists_extension
    (h : ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 3)⦄, 0 < i → i < Fin.last (n + 2) →
      ∀ F₀ : EnrichedFunctor SSet.{v} (SSet.Thickening (Λ[n + 2, i] : SSet.{v})) C,
        ∃ F : EnrichedFunctor SSet.{v} (SSet.Thickening (Δ[n + 2] : SSet.{v})) C,
          (SSet.Thickening.map Λ[n + 2, i].ι).comp SSet F = F₀) :
    SSet.Quasicategory (SimplicialNerve C) where
  hornFilling' n i σ₀ h0 hn := by
    set σ₀' := (SSet.hornULiftIso.{v, u} (n + 2) i).hom ≫ σ₀
    obtain ⟨σ', hσ'⟩ := (SSet.Thickening.exists_extension_iff Λ[n + 2, i].ι σ₀').2
      (h h0 hn _)
    refine ⟨(SSet.stdSimplexULiftIso.{v, u} ⦋n + 2⦌).inv ≫ σ', ?_⟩
    rw [← cancel_epi (SSet.hornULiftIso.{v, u} (n + 2) i).hom, ← Category.assoc,
      SSet.hornULiftIso_hom_ι, Category.assoc, Iso.hom_inv_id_assoc, hσ']

end SimplicialNerve

namespace CordierPorter

/-- **Extending simplicial functors from a horn** (Kerodon Corollary 2.4.5.10, in the form used
for Theorem 2.4.5.1): if `C` is locally Kan, every simplicial functor `F₀ : Path[Λⁿ⁺²ᵢ] ⥤ C`
extends to `Path[Δⁿ⁺²]`. By `thickening_horn`, `F₀` is a simplicial functor `G` on `HornPath`;
extending it amounts to extending its map `⊓ⁿ⁺¹ᵢ → Hom_C(G 0, G (n + 2))` on the hollow cube to the
whole cube (`extend`), which is possible since `Hom_C(G 0, G (n + 2))` is a Kan complex
(`anodyne_hornHom`, Kerodon Corollary 2.4.5.12). -/
@[kerodon 00LT]
theorem exists_extension [LocallyKan C] {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i)
    (hn : i < Fin.last (n + 2))
    (F₀ : EnrichedFunctor SSet.{v} (SSet.Thickening (Λ[n + 2, i] : SSet.{v})) C) :
    ∃ F : EnrichedFunctor SSet.{v} (SSet.Thickening (Δ[n + 2] : SSet.{v})) C,
      (SSet.Thickening.map Λ[n + 2, i].ι).comp SSet F = F₀ := by
  obtain ⟨e, he⟩ := thickening_horn.{v} h0 hn
  set G := e.inv.comp SSet F₀
  obtain ⟨lam, hlam⟩ := SSet.anodyneExtensions.exists_extension
    (anodyne_hornHom n i h0 hn (pt n 0) (pt n (Fin.last _)))
    (G.map (hp n i (pt n 0)) (hp n i (pt n (Fin.last _))))
  refine ⟨(SSet.Thickening.toTh (n + 2)).comp SSet (extend h0 hn G lam hlam), ?_⟩
  rw [← EnrichedFunctor.comp_assoc, he, EnrichedFunctor.comp_assoc, hornIncl_comp_extend,
    ← EnrichedFunctor.comp_assoc, e.hom_inv_id, EnrichedFunctor.id_comp]

end CordierPorter

/-- **Cordier–Porter** (Kerodon Theorem 2.4.5.1): the homotopy coherent nerve of a locally Kan
simplicial category is a quasicategory. Kerodon's proof: an inner horn `Λⁿᵢ → N^hc(C)` is a
simplicial functor `Path[Λⁿᵢ] ⥤ C` (`quasicategory_of_exists_extension`), and these extend to
`Path[Δⁿ]` (`CordierPorter.exists_extension`). -/
@[kerodon 00LJ]
instance SimplicialNerve.quasicategory [LocallyKan C] : SSet.Quasicategory (SimplicialNerve C) :=
  SimplicialNerve.quasicategory_of_exists_extension fun _ _ h0 hn F₀ ↦
    CordierPorter.exists_extension h0 hn F₀

end CategoryTheory
