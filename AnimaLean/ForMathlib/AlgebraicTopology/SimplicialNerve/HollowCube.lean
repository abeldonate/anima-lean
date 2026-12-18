import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialSet.Horn

universe v

open CategoryTheory MonoidalCategory Simplicial SimplicialThickening SimplicialNerve

namespace SSet

/-- The cube `□ᴵ = N(𝒫(I))`: the nerve of the power set of `I`, ordered by inclusion. An
`m`-simplex is a chain `S₀ ⊆ ⋯ ⊆ Sₘ` of subsets of `I`. -/
@[kerodon 00LK]
abbrev cube (I : Type v) : SSet.{v} := nerve (Set I)

namespace cube

variable {I : Type v}

/-- The hollow cube `⊓ᴵᵢ`: the union of all the faces of `□ᴵ` except the one on which the
coordinate `i` is constantly `0`. A face is given by a coordinate `j` and a value `ε`: the chains
`S₀ ⊆ ⋯ ⊆ Sₘ` with `j ∈ Sₜ ↔ ε` for every `t`. -/
@[kerodon 00LN]
def hollow (i : I) : (cube I).Subcomplex where
  obj _ := {x | ∃ j ε, (j, ε) ≠ (i, false) ∧ ∀ t, j ∈ x.obj t ↔ ε = true}
  map _ _ := fun ⟨j, ε, h, hx⟩ ↦ ⟨j, ε, h, fun _ ↦ hx _⟩

/-- The homotopy on `□ᴵ` from the identity to "add the coordinate `i`": it adds `i` to the subsets
where the `Δ¹`-coordinate is `1`. It exhibits `⊓ᴵᵢ ↪ □ᴵ` as a retract of a pushout-product. -/
def addVertex (i : I) : cube I ⊗ Δ[1] ⟶ cube I where
  app _ := TypeCat.ofHom fun y ↦
    { obj t := {c | c ∈ y.1.obj t ∨ c = i ∧ stdSimplex.asOrderHom y.2 t = 1}
      map {s t} φ := homOfLE (by
        rintro c (h | ⟨rfl, h⟩)
        · exact Or.inl (leOfHom (y.1.map φ) h)
        · exact Or.inr ⟨rfl, le_antisymm (Fin.le_last _)
            (h ▸ (stdSimplex.asOrderHom y.2).monotone (leOfHom φ))⟩)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality _ _ _ := by
    ext
    rfl

/-- The inclusion of the hollow cube into the cube is anodyne. It is a retract (via `ι₀` and
`addVertex`) of the pushout-product of `⊓ᴵᵢ ↪ □ᴵ` with the anodyne map `Λ[1, 1] ↪ Δ[1]`. -/
lemma anodyne_hollow (i : I) : anodyneExtensions (hollow i).ι := by
  refine anodyneExtensions.of_retract_ι (anodyneExtensions_unionProd_ι (hollow i) _
    (anodyneExtensions.horn_ι 1)) ι₀ (addVertex i) ?_ (fun p x hx ↦ ?_) ?_
  · ext p x t c
    refine ⟨?_, fun h ↦ Or.inl h⟩
    rintro (h | ⟨-, h⟩)
    exacts [h, absurd (show (0 : Fin 2) = 1 from h) (by decide)]
  · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)
  · rintro p ⟨y, w⟩ hy
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with hw | ⟨j, ε, h, hj⟩
    · exact ⟨i, true, by simp, fun t ↦ iff_of_true
        (Or.inr ⟨rfl, (mem_horn_one_iff 1 w).1 hw t⟩) rfl⟩
    · refine ⟨j, ε, h, fun t ↦ ⟨?_, fun h' ↦ Or.inl ((hj t).2 h')⟩⟩
      rintro (h' | ⟨rfl, -⟩)
      · exact (hj t).1 h'
      · cases ε
        · exact absurd rfl h
        · rfl

end cube

end SSet

namespace CategoryTheory.CordierPorter

open SSet

variable (n : ℕ) (i : Fin (n + 3))

/-- The vertex `k` of `[n + 2]`. -/
abbrev pt (k : Fin (n + 3)) : Th.{v} (n + 2) := ⟨⟨k⟩⟩

variable {n} in
lemma th_ext {a b : Th.{v} (n + 2)} (h : a.as.down = b.as.down) : a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  obtain rfl : a = b := h
  rfl

/-- The interior vertices `1, …, n + 1` of `[n + 2]`: the coordinates of the cube
`Hom_{Path[n + 2]}(0, n + 2)`. -/
abbrev Interior : Type v := ULift.{v} {k : Fin (n + 3) // 0 < k ∧ k < Fin.last _}

/-- **The hom-object `Hom_{Path[n + 2]}(0, n + 2)` is the cube `□ⁿ⁺¹`** (Kerodon Remark 2.4.5.4):
a path from `0` to `n + 2` is determined by its set of interior vertices. -/
@[kerodon 00LM]
def homCubeIso : nerve (pt.{v} n 0 ⟶ pt n (Fin.last _)) ≅ cube (Interior.{v} n) where
  hom :=
    { app _ := TypeCat.ofHom fun x ↦
        { obj t := {k | (⟨k.down.1⟩ : ULift (Fin (n + 3))) ∈ (x.obj t).I}
          map φ := homOfLE fun _ hk ↦ (x.map φ).hom.down.down hk
          map_id _ := Subsingleton.elim _ _
          map_comp _ _ := Subsingleton.elim _ _ }
      naturality _ _ _ := by
        ext
        rfl }
  inv :=
    { app _ := TypeCat.ofHom fun y ↦
        { obj t :=
            { I := {c | c.down = 0 ∨ c.down = Fin.last _ ∨ ∃ k ∈ y.obj t, c = ⟨k.down.1⟩}
              left := Or.inl rfl
              right := Or.inr (Or.inl rfl)
              left_le _ _ := Fin.zero_le _
              le_right _ _ := Fin.le_last _ }
          map φ := ⟨⟨⟨by
            rintro c (h | h | ⟨k, hk, rfl⟩)
            exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨k, leOfHom (y.map φ) hk, rfl⟩)]⟩⟩⟩
          map_id _ := Subsingleton.elim _ _
          map_comp _ _ := Subsingleton.elim _ _ }
      naturality _ _ _ := by
        ext
        rfl }
  hom_inv_id := by
    ext m x t c
    change (c.down = 0 ∨ c.down = Fin.last _ ∨
      ∃ k : Interior.{v} n, (⟨k.down.1⟩ : ULift (Fin (n + 3))) ∈ (x.obj t).I ∧ c = ⟨k.down.1⟩) ↔
        c ∈ (x.obj t).I
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro (h | h | ⟨k, hk, rfl⟩)
      · exact (show c = ⟨0⟩ from congr_arg ULift.up h) ▸ (x.obj t).left
      · exact (show c = ⟨Fin.last _⟩ from congr_arg ULift.up h) ▸ (x.obj t).right
      · exact hk
    · by_cases h0 : c.down = 0
      · exact Or.inl h0
      by_cases hn : c.down = Fin.last _
      · exact Or.inr (Or.inl hn)
      exact Or.inr (Or.inr ⟨⟨c.down, lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h0),
        lt_of_le_of_ne (Fin.le_last _) hn⟩, hc, rfl⟩)
  inv_hom_id := by
    ext m y t k
    change (k.down.1 = 0 ∨ k.down.1 = Fin.last _ ∨
      ∃ k' ∈ y.obj t, (⟨k.down.1⟩ : ULift (Fin (n + 3))) = ⟨k'.down.1⟩) ↔ k ∈ y.obj t
    refine ⟨?_, fun hk ↦ ?_⟩
    · rintro (h | h | ⟨k', hk', e⟩)
      · exact absurd h k.down.2.1.ne'
      · exact absurd h k.down.2.2.ne
      · obtain rfl : k = k' := ULift.ext _ _ (Subtype.ext (congr_arg ULift.down e))
        exact hk'
    · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)

/-- The hom-objects of the path category of the horn `Λ[n + 2, i]`, as subcomplexes of the
hom-objects of `Path[n + 2]` (Kerodon Proposition 2.4.5.8): the chains of paths from `a` to `b`
which avoid some vertex `k ≠ i` (they come from the face opposite `k`), or which pass through
some vertex `k` strictly between `a` and `b` (they are composites).

For `(a, b) ≠ (0, n + 2)` this is everything (`hornHom_eq_top`), and for `(a, b) = (0, n + 2)` it is
the hollow cube `⊓ⁿ⁺¹ᵢ` under `homCubeIso` (`mem_hornHom_iff`). -/
def hornHom (a b : Th.{v} (n + 2)) : (nerve (a ⟶ b)).Subcomplex where
  obj _ := {x | (∃ k, k ≠ i ∧ ∀ t, (⟨k⟩ : ULift (Fin (n + 3))) ∉ (x.obj t).I) ∨
    ∃ k, a.as.down < k ∧ k < b.as.down ∧ ∀ t, (⟨k⟩ : ULift (Fin (n + 3))) ∈ (x.obj t).I}
  map _ := by
    rintro x (⟨k, hk, h⟩ | ⟨k, h₁, h₂, h⟩)
    exacts [Or.inl ⟨k, hk, fun t ↦ h _⟩, Or.inr ⟨k, h₁, h₂, fun t ↦ h _⟩]

variable {n i}

/-- Away from `(0, n + 2)`, every chain avoids `0` or `n + 2`, so `hornHom` is everything. -/
lemma hornHom_eq_top (h0 : 0 < i) (hn : i < Fin.last (n + 2)) {a b : Th.{v} (n + 2)}
    (h : ¬ (a = pt n 0 ∧ b = pt n (Fin.last _))) : hornHom n i a b = ⊤ :=
  top_unique fun p x _ ↦ Or.inl <| by
    by_cases ha : a.as.down = 0
    · exact ⟨Fin.last _, hn.ne', fun t ht ↦ h ⟨th_ext ha,
        th_ext (le_antisymm (Fin.le_last _) ((x.obj t).le_right _ ht))⟩⟩
    · exact ⟨0, h0.ne, fun t ht ↦ ha (Fin.le_zero_iff.1 ((x.obj t).left_le _ ht))⟩

/-- On `Hom(0, n + 2)`, `hornHom` is the hollow cube `⊓ⁿ⁺¹ᵢ` (Kerodon Proposition 2.4.5.8). -/
lemma mem_hornHom_iff (h0 : 0 < i) (hn : i < Fin.last (n + 2)) {p : SimplexCategoryᵒᵖ}
    (x : (nerve (pt.{v} n 0 ⟶ pt n (Fin.last _))).obj p) :
    x ∈ (hornHom n i _ _).obj p ↔
      (homCubeIso.{v} n).hom.app p x ∈ (cube.hollow (⟨⟨i, h0, hn⟩⟩ : Interior.{v} n)).obj p := by
  have h0' (t) : (⟨0⟩ : ULift (Fin (n + 3))) ∈ (x.obj t).I := (x.obj t).left
  have hn' (t) : (⟨Fin.last _⟩ : ULift (Fin (n + 3))) ∈ (x.obj t).I := (x.obj t).right
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, h₁, h₂, h⟩)
    · have hk0 : 0 < k := lt_of_le_of_ne (Fin.zero_le _) fun e ↦ h 0 (e ▸ h0' 0)
      have hkn : k < Fin.last _ := lt_of_le_of_ne (Fin.le_last _) fun e ↦ h 0 (e ▸ hn' 0)
      refine ⟨⟨⟨k, hk0, hkn⟩⟩, false, fun e ↦ hk ?_, fun t ↦ iff_of_false (h t) (by simp)⟩
      exact congr_arg (fun j : Interior.{v} n ↦ j.down.1) (Prod.mk.inj e).1
    · exact ⟨⟨⟨k, h₁, h₂⟩⟩, true, by simp, fun t ↦ iff_of_true (h t) rfl⟩
  · rintro ⟨⟨⟨k, hk0, hkn⟩⟩, ε, hne, h⟩
    cases ε
    · refine Or.inl ⟨k, fun e ↦ hne ?_, fun t hk ↦ absurd ((h t).1 hk) (by simp)⟩
      subst e
      rfl
    · exact Or.inr ⟨k, hk0, hkn, fun t ↦ (h t).2 rfl⟩

/-- The identity chain `{a}` lies in `hornHom`: it avoids a vertex other than `a` and `i`. -/
lemma id_mem_hornHom (a : Th.{v} (n + 2)) (p : SimplexCategoryᵒᵖ) :
    (eId SSet a).app p PUnit.unit ∈ (hornHom n i a a).obj p := by
  obtain ⟨k, hk, hka⟩ : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ a.as.down := by
    by_contra! h
    have h₀ := h ⟨0, by omega⟩
    have h₁ := h ⟨1, by omega⟩
    have h₂ := h ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h₀ h₁ h₂
    omega
  exact Or.inl ⟨k, hk, fun t ht ↦ hka (congr_arg ULift.down (Set.mem_singleton_iff.1 ht))⟩

/-- `hornHom` is closed under composition: a composite through a vertex `b` strictly between `a`
and `c` passes through `b`, and a composite with an identity changes nothing. -/
lemma union_mem_hornHom {a b c : Th.{v} (n + 2)} {p : SimplexCategoryᵒᵖ}
    {x : (nerve (a ⟶ b)).obj p} {y : (nerve (b ⟶ c)).obj p} (hx : x ∈ (hornHom n i a b).obj p)
    (hy : y ∈ (hornHom n i b c).obj p) : union x y ∈ (hornHom n i a c).obj p := by
  by_cases hab : a.as.down = b.as.down
  · obtain rfl := th_ext hab
    rwa [chain_eq_id x, id_union]
  by_cases hbc : b.as.down = c.as.down
  · obtain rfl := th_ext hbc
    rwa [chain_eq_id y, union_id]
  exact Or.inr ⟨b.as.down,
    lt_of_le_of_ne (show a.as.down ≤ b.as.down from (x.obj 0).left_le _ (x.obj 0).right) hab,
    lt_of_le_of_ne (show b.as.down ≤ c.as.down from (y.obj 0).left_le _ (y.obj 0).right) hbc,
    fun t ↦ Or.inr (y.obj t).left⟩

variable (n i) in
/-- The inclusion of each `hornHom` is anodyne: on `Hom(0, n + 2)` it is the hollow cube
(`mem_hornHom_iff`, `cube.anodyne_hollow`), elsewhere it is everything. -/
lemma anodyne_hornHom (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (a b : Th.{v} (n + 2)) :
    anodyneExtensions (hornHom n i a b).ι := by
  by_cases h : a = pt n 0 ∧ b = pt n (Fin.last _)
  · obtain ⟨rfl, rfl⟩ := h
    refine anodyneExtensions.of_retract_ι (cube.anodyne_hollow _) (homCubeIso n).hom
      (homCubeIso n).inv (homCubeIso n).hom_inv_id (fun p x hx ↦ (mem_hornHom_iff h0 hn x).1 hx)
      (fun p y hy ↦ (mem_hornHom_iff h0 hn _).2 ?_)
    change ((homCubeIso n).inv ≫ (homCubeIso n).hom).app p y ∈ _
    rwa [Iso.inv_hom_id]
  · rw [hornHom_eq_top h0 hn h]
    exact .of_isIso (Subcomplex.topIso _).hom

end CategoryTheory.CordierPorter
