import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve.HollowCube
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve.StdSimplex

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory SimplicialThickening
  SimplicialNerve

namespace CategoryTheory.CordierPorter

variable (n : ℕ) (i : Fin (n + 3))

/-- The objects of the path category of the horn `Λ[n + 2, i]`: the vertices of `[n + 2]`. The
horn vertex `i` is a parameter because the hom-objects depend on it. -/
@[nolint unusedArguments]
structure HornObj (n : ℕ) (i : Fin (n + 3)) : Type v where
  /-- The underlying vertex. -/
  as : Th.{v} (n + 2)

/-- The hom-objects of the path category of the horn are the subcomplexes `hornHom`: everything,
except the hollow cube in `Hom(0, n + 2)`. Composition is the union of chains of paths. -/
instance : EnrichedCategory SSet.{v} (HornObj.{v} n i) where
  Hom a b := hornHom n i a.as b.as
  id a := SSet.Subcomplex.lift (eId SSet a.as) (by
    rintro p _ ⟨⟨⟩, rfl⟩
    exact id_mem_hornHom a.as p)
  comp a b c := SSet.Subcomplex.lift
    (((hornHom n i a.as b.as).ι ⊗ₘ (hornHom n i b.as c.as).ι) ≫ eComp SSet a.as b.as c.as) (by
      rintro p _ ⟨⟨x, y⟩, rfl⟩
      exact union_mem_hornHom x.2 y.2)
  id_comp _ _ := by
    ext p x
    exact Subtype.ext (id_union x.1)
  comp_id _ _ := by
    ext p x
    exact Subtype.ext (union_id x.1)
  assoc _ _ _ _ := by
    ext p w
    exact Subtype.ext (union_assoc w.1.1 w.2.1.1 w.2.2.1)

/-- The explicit model of the path category of the horn `Λ[n + 2, i]`: the simplicial
thickening of `[n + 2]` with `Hom(0, n + 2)` replaced by the hollow cube (Kerodon Proposition
2.4.5.8 identifies it with `Path[Λ[n + 2, i]]`, see `thickening_horn`). -/
abbrev HornPath := ForgetEnrichment SSet.{v} (HornObj.{v} n i)

/-- The vertex `a`, as an object of `HornPath`. -/
abbrev hp (a : Th.{v} (n + 2)) : HornPath.{v} n i := ForgetEnrichment.of SSet ⟨a⟩

/-- The inclusion of the path category of the horn into the simplicial thickening of `[n + 2]`. -/
def hornIncl : EnrichedFunctor SSet.{v} (HornPath.{v} n i) (Th.{v} (n + 2)) where
  obj a := (ForgetEnrichment.to SSet a).as
  map a b := (hornHom n i (ForgetEnrichment.to SSet a).as (ForgetEnrichment.to SSet b).as).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Extension

variable {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
  (G : EnrichedFunctor SSet.{v} (HornPath.{v} n i) C)
  (lam : nerve (pt.{v} n 0 ⟶ pt n (Fin.last _)) ⟶
    sHom (G.obj (hp n i (pt n 0))) (G.obj (hp n i (pt n (Fin.last _)))))
  (hlam : (hornHom n i _ _).ι ≫ lam = G.map (hp n i (pt n 0)) (hp n i (pt n (Fin.last _))))

include h0 hn

/-- The maps on hom-objects of the extension of `G` to the simplicial thickening of `[n + 2]`:
`lam` on `Hom(0, n + 2)`, and `G` everywhere else, where the hom-objects of `HornPath` are those
of the simplicial thickening. -/
noncomputable def extendMap (a b : Th.{v} (n + 2)) :
    nerve (a ⟶ b) ⟶ sHom (G.obj (hp n i a)) (G.obj (hp n i b)) := by
  classical
  exact if h : a = pt n 0 ∧ b = pt n (Fin.last _) then
      (by obtain ⟨rfl, rfl⟩ := h; exact lam)
    else SSet.Subcomplex.lift (B := hornHom n i a b) (𝟙 _)
      (by rw [hornHom_eq_top h0 hn h]; exact le_top) ≫ G.map (hp n i a) (hp n i b)

include hlam in
/-- On `hornHom`, the extension agrees with `G`. -/
lemma extendMap_app {a b : Th.{v} (n + 2)} {p : SimplexCategoryᵒᵖ} (x : (nerve (a ⟶ b)).obj p)
    (hx : x ∈ (hornHom n i a b).obj p) :
    (extendMap h0 hn G lam a b).app p x = (G.map (hp n i a) (hp n i b)).app p ⟨x, hx⟩ := by
  by_cases h : a = pt n 0 ∧ b = pt n (Fin.last _)
  · obtain ⟨rfl, rfl⟩ := h
    rw [extendMap, dite_eq_left ⟨rfl, rfl⟩]
    exact congr_arg (fun f ↦ f.app p ⟨x, hx⟩) hlam
  · rw [extendMap, dite_eq_right h]
    rfl

/-- `G` extends to a simplicial functor out of the simplicial thickening of `[n + 2]`. This is
Kerodon Prop. 2.4.5.9 (`00LS`) for `HornPath ⊆ Th (n + 2)`: the two differ only in
`Hom(0, n + 2)`, so an extension is the same as a map on `Hom(0, n + 2)` extending `G`. -/
@[kerodon 00LS]
noncomputable def extend : EnrichedFunctor SSet.{v} (Th.{v} (n + 2)) C where
  obj a := G.obj (hp n i a)
  map := extendMap h0 hn G lam
  map_id a := by
    ext p ⟨⟩
    change (extendMap h0 hn G lam a a).app p ((eId SSet a).app p PUnit.unit) = idS _ p
    rw [extendMap_app h0 hn G lam hlam _ (id_mem_hornHom a p)]
    exact congr_arg (fun f ↦ f.app p PUnit.unit) (G.map_id (hp n i a))
  map_comp a b c := by
    ext p ⟨x, y⟩
    change (extendMap h0 hn G lam a c).app p (union x y) =
      comp ((extendMap h0 hn G lam a b).app p x) ((extendMap h0 hn G lam b c).app p y)
    have hab : a.as.down ≤ b.as.down := (x.obj 0).left_le _ (x.obj 0).right
    have hbc : b.as.down ≤ c.as.down := (y.obj 0).left_le _ (y.obj 0).right
    by_cases h₁ : a = pt n 0 ∧ b = pt n (Fin.last _)
    · obtain ⟨rfl, rfl⟩ := h₁
      obtain rfl := th_ext (le_antisymm (Fin.le_last _) hbc)
      rw [chain_eq_id y, union_id, extendMap_app h0 hn G lam hlam _ (id_mem_hornHom _ p)]
      exact ((comp_idS _).symm.trans (congr_arg (comp _) (congr_arg (fun f ↦ f.app p PUnit.unit)
        (G.map_id (hp n i (pt n (Fin.last _))))).symm))
    by_cases h₂ : b = pt n 0 ∧ c = pt n (Fin.last _)
    · obtain ⟨rfl, rfl⟩ := h₂
      obtain rfl := th_ext (b := pt n 0) (Fin.le_zero_iff.1 hab)
      rw [chain_eq_id x, id_union, extendMap_app h0 hn G lam hlam _ (id_mem_hornHom _ p)]
      exact ((idS_comp _).symm.trans (congr_arg (comp · _) (congr_arg (fun f ↦ f.app p PUnit.unit)
        (G.map_id (hp n i (pt n 0)))).symm))
    have hx : x ∈ (hornHom n i a b).obj p := by rw [hornHom_eq_top h0 hn h₁]; trivial
    have hy : y ∈ (hornHom n i b c).obj p := by rw [hornHom_eq_top h0 hn h₂]; trivial
    rw [extendMap_app h0 hn G lam hlam _ (union_mem_hornHom hx hy),
      extendMap_app h0 hn G lam hlam _ hx, extendMap_app h0 hn G lam hlam _ hy]
    exact congr_arg (fun f ↦ f.app p (⟨x, hx⟩, ⟨y, hy⟩))
      (G.map_comp (hp n i a) (hp n i b) (hp n i c))

/-- `extend` extends `G` along `hornIncl`. -/
lemma hornIncl_comp_extend :
    EnrichedFunctor.comp SSet (hornIncl n i) (extend h0 hn G lam hlam) = G := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun a b ↦ (Category.comp_id _).trans ?_
  ext p x
  exact extendMap_app h0 hn G lam hlam x.1 x.2

end Extension

end CategoryTheory.CordierPorter
