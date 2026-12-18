import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialSet.PinchedHom

universe v u

open CategoryTheory Simplicial Opposite SimplicialCategory SimplicialThickening

/-! ### Constant simplices and vertices of `N^hc(C)` -/

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The constant `k`-simplex of `N^hc(C)` at an object `X`: the simplicial functor
`Path[k] ⥤ C` sending every vertex to `X` and every chain of paths to the identity. -/
def constSimplex (X : C) (k : ℕ) : Simplex C k where
  obj _ := X
  map _ _ :=
    { app m := TypeCat.ofHom fun _ ↦ idS X m
      naturality _ _ f := by
        ext
        exact (idS_map X f).symm }
  map_id _ := by
    ext m ⟨⟩
    rfl
  map_comp _ _ _ := by
    ext m ⟨x, y⟩
    exact (idS_comp _).symm

lemma val_constSimplex (X : C) {k : ℕ} {a b : Th.{v} k} {m : SimplexCategoryᵒᵖ}
    (c : (nerve (a ⟶ b)).obj m) : val (constSimplex X k) c = ⟨X, X, idS X m⟩ :=
  rfl

lemma restr_constSimplex (X : C) {p k : ℕ} (f : ⦋p⦌ ⟶ ⦋k⦌) :
    restr f (constSimplex X k) = constSimplex X p :=
  eq_of_val fun _ _ _ _ ↦ rfl

/-- The vertex of `N^hc(C)` given by an object (Kerodon Example 2.4.3.9). -/
abbrev vertex (X : C) : (SimplicialNerve C) _⦋0⦌ := constSimplex X 0

lemma constSimplex_vertex (X : C) (k : ℕ) :
    (SimplicialNerve C).constSimplex (vertex X) k = constSimplex X k :=
  restr_constSimplex X _

lemma eq_vertex (E : Simplex C 0) : E = vertex (E.obj ⟨⟨0⟩⟩) := by
  refine eq_of_val fun a b m c ↦ ?_
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [chain_eq_id c, val_constSimplex, val, map_idS]

/-- **The vertices of `N^hc(C)` are the objects of `C`** (Kerodon Example 2.4.3.9). -/
@[kerodon 00KW]
def vertexEquiv : (SimplicialNerve C) _⦋0⦌ ≃ C where
  toFun E := E.obj ⟨⟨0⟩⟩
  invFun := vertex
  left_inv E := (eq_vertex E).symm
  right_inv _ := rfl

end CategoryTheory.SimplicialNerve

/-! ### The cosimplicial simplicial set `Q•` -/

namespace SSet

/-- An `m`-simplex of `Qⁿ` (Kerodon Example 4.6.7.27, with paths ordered by inclusion): a chain
`{i} = S₀ ⊆ S₁ ⊆ ⋯ ⊆ Sₘ` of subsets of `[n]` all of whose elements are at most `i`. -/
@[ext]
structure QSimplex (n m : ℕ) where
  /-- The common maximum of the subsets. -/
  i : Fin (n + 1)
  /-- The chain of subsets. -/
  S : Fin (m + 1) → Set (Fin (n + 1))
  mono : Monotone S
  zero : S 0 = {i}
  le : ∀ t, ∀ k ∈ S t, k ≤ i

namespace QSimplex

variable {n n' n'' m m' m'' : ℕ} (q : QSimplex n m)

lemma mem (t : Fin (m + 1)) : q.i ∈ q.S t :=
  q.mono (Fin.zero_le t) (q.zero ▸ rfl)

/-- The simplicial operators of `Qⁿ`: restrict along `f`, then cut the chain at the least element
`k` of its first subset (the part after `k` is an identity in `Path[Σ(Δⁿ)]`). -/
noncomputable def restrict (f : ⦋m'⦌ ⟶ ⦋m⦌) : QSimplex n m' where
  i := sInf (q.S (f.toOrderHom 0))
  S t := q.S (f.toOrderHom t) ∩ Set.Iic (sInf (q.S (f.toOrderHom 0)))
  mono _ _ h := Set.inter_subset_inter_left _ (q.mono (f.toOrderHom.monotone h))
  zero := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨csInf_mem ⟨_, q.mem _⟩, Set.mem_Iic.2 le_rfl⟩, fun _ hk ↦ le_antisymm hk.2 (sInf_le hk.1)⟩
  le _ _ hk := hk.2

lemma restrict_id : q.restrict (𝟙 _) = q := by
  have h : sInf (q.S 0) = q.i := by rw [q.zero, sInf_singleton]
  ext1
  · exact h
  · funext t
    change q.S t ∩ Set.Iic (sInf (q.S 0)) = q.S t
    rw [h, Set.inter_eq_left]
    exact q.le t

lemma sInf_restrict (f : ⦋m'⦌ ⟶ ⦋m⦌) (g : ⦋m''⦌ ⟶ ⦋m'⦌) :
    sInf (q.S (f.toOrderHom (g.toOrderHom 0)) ∩ Set.Iic (sInf (q.S (f.toOrderHom 0)))) =
      sInf (q.S (f.toOrderHom (g.toOrderHom 0))) := by
  have hne : (q.S (f.toOrderHom (g.toOrderHom 0))).Nonempty := ⟨_, q.mem _⟩
  have hk : sInf (q.S (f.toOrderHom 0)) ∈ q.S (f.toOrderHom (g.toOrderHom 0)) :=
    q.mono (f.toOrderHom.monotone (Fin.zero_le _)) (csInf_mem ⟨_, q.mem _⟩)
  refine le_antisymm (sInf_le ⟨csInf_mem hne, sInf_le hk⟩)
    (sInf_le_sInf Set.inter_subset_left)

lemma restrict_comp (f : ⦋m'⦌ ⟶ ⦋m⦌) (g : ⦋m''⦌ ⟶ ⦋m'⦌) :
    (q.restrict f).restrict g = q.restrict (g ≫ f) := by
  have h := q.sInf_restrict f g
  ext1
  · exact h
  · funext t
    change (q.S (f.toOrderHom (g.toOrderHom t)) ∩ Set.Iic (sInf (q.S (f.toOrderHom 0)))) ∩
      Set.Iic (sInf (q.S (f.toOrderHom (g.toOrderHom 0)) ∩ Set.Iic (sInf (q.S (f.toOrderHom 0))))) =
        q.S (f.toOrderHom (g.toOrderHom t)) ∩ Set.Iic (sInf (q.S (f.toOrderHom (g.toOrderHom 0))))
    rw [h, Set.inter_assoc, Set.Iic_inter_Iic, inf_eq_right.2]
    exact sInf_le (q.mono (f.toOrderHom.monotone (Fin.zero_le _)) (csInf_mem ⟨_, q.mem _⟩))

/-- The cosimplicial operators of `Q•`: take images under `α : [n] → [n']`. -/
def image (α : ⦋n⦌ ⟶ ⦋n'⦌) : QSimplex n' m where
  i := α.toOrderHom q.i
  S t := α.toOrderHom '' q.S t
  mono _ _ h := Set.image_mono (q.mono h)
  zero := by rw [q.zero, Set.image_singleton]
  le t := by
    rintro _ ⟨k, hk, rfl⟩
    exact α.toOrderHom.monotone (q.le t k hk)

lemma image_id : q.image (𝟙 _) = q := by
  ext1
  · rfl
  · funext t
    exact Set.image_id _

lemma image_comp (α : ⦋n⦌ ⟶ ⦋n'⦌) (β : ⦋n'⦌ ⟶ ⦋n''⦌) :
    q.image (α ≫ β) = (q.image α).image β := by
  ext1
  · rfl
  · funext t
    exact Set.image_comp β.toOrderHom α.toOrderHom (q.S t)

lemma image_restrict (α : ⦋n⦌ ⟶ ⦋n'⦌) (f : ⦋m'⦌ ⟶ ⦋m⦌) :
    (q.image α).restrict f = (q.restrict f).image α := by
  set S := q.S (f.toOrderHom 0)
  have hS : S.Nonempty := ⟨_, q.mem _⟩
  have hmin : sInf (α.toOrderHom '' S) = α.toOrderHom (sInf S) :=
    le_antisymm (sInf_le ⟨_, csInf_mem hS, rfl⟩)
      (le_sInf (by rintro _ ⟨s, hs, rfl⟩; exact α.toOrderHom.monotone (sInf_le hs)))
  ext1
  · exact hmin
  · funext t
    change α.toOrderHom '' q.S (f.toOrderHom t) ∩ Set.Iic (sInf (α.toOrderHom '' S)) =
      α.toOrderHom '' (q.S (f.toOrderHom t) ∩ Set.Iic (sInf S))
    rw [hmin]
    refine Set.Subset.antisymm ?_ (Set.image_inter_subset _ _ _ |>.trans
      (Set.inter_subset_inter_right _ (by
        rintro _ ⟨k, hk, rfl⟩
        exact α.toOrderHom.monotone hk)))
    rintro _ ⟨⟨k, hk, rfl⟩, hle⟩
    by_cases h : k ≤ sInf S
    · exact ⟨k, ⟨hk, h⟩, rfl⟩
    · refine ⟨sInf S, ⟨q.mono (f.toOrderHom.monotone (Fin.zero_le _)) (csInf_mem hS),
        Set.mem_Iic.2 le_rfl⟩, le_antisymm (α.toOrderHom.monotone (le_of_not_ge h)) hle⟩

end QSimplex

/-- The simplicial set `Qⁿ = Φ(Δⁿ) = Hom_{Path[Σ(Δⁿ)]}(x, y)` (Kerodon Example 4.6.7.27, with paths
ordered by inclusion). -/
@[kerodon 01M0]
noncomputable def Q (n : ℕ) : SSet.{v} where
  obj m := ULift.{v} (QSimplex n m.unop.len)
  map f := TypeCat.ofHom fun q ↦ ⟨q.down.restrict f.unop⟩
  map_id _ := by
    ext q : 3
    exact congr_arg ULift.up (q.down.restrict_id)
  map_comp f g := by
    ext q : 3
    exact congr_arg ULift.up (q.down.restrict_comp f.unop g.unop).symm

/-- The cosimplicial simplicial set `Q• : [n] ↦ Qⁿ` (Kerodon Remark 4.6.7.20). -/
@[kerodon 01LT]
noncomputable def QFunctor : SimplexCategory ⥤ SSet.{v} where
  obj n := Q.{v} n.len
  map α :=
    { app _ := TypeCat.ofHom fun q ↦ ⟨q.down.image α⟩
      naturality _ _ f := by
        ext q : 3
        exact congr_arg ULift.up (q.down.image_restrict α f.unop).symm }
  map_id _ := by
    ext m q : 4
    exact congr_arg ULift.up q.down.image_id
  map_comp α β := by
    ext m q : 4
    exact congr_arg ULift.up (q.down.image_comp α β)

/-- The simplicial set `Sing^Q(B)` whose `n`-simplices are the maps `Qⁿ ⟶ B` (Kerodon Remark
4.6.7.20). -/
@[kerodon 01LT]
noncomputable def singQ (B : SSet.{v}) : SSet.{v} where
  obj n := QFunctor.obj n.unop ⟶ B
  map f := TypeCat.ofHom fun g ↦ QFunctor.map f.unop ≫ g
  map_id _ := by
    ext g : 3
    exact (congr_arg (· ≫ g) (QFunctor.map_id _)).trans (Category.id_comp g)
  map_comp f g := by
    ext h : 3
    exact (congr_arg (· ≫ h) (QFunctor.map_comp g.unop f.unop)).trans (Category.assoc _ _ _)

end SSet

/-! ### Chains of paths in `Path[n + 1]` starting at `0` -/

namespace CategoryTheory.SimplicialNerve

open SSet

variable {n : ℕ}

/-- The vertex `0` of `[n + 1]`. -/
abbrev th0 (n : ℕ) : Th.{v} (n + 1) := ⟨⟨0⟩⟩

/-- The vertex `j + 1` of `[n + 1]`. -/
abbrev thSucc (j : Fin (n + 1)) : Th.{v} (n + 1) := ⟨⟨j.succ⟩⟩

/-- The chain of paths `{0} ∪ (S₀ + 1) ⊆ ⋯ ⊆ {0} ∪ (Sₘ + 1)` from `0` to `i + 1` in `[n + 1]`
given by an `m`-simplex of `Qⁿ`: the generator `u(σ, I)` of Kerodon Remark 4.6.7.13 for the
simplex `σ : Δ⁰ ⋆ Δⁿ → Σ(Δⁿ)`. -/
def toChain {m : SimplexCategoryᵒᵖ} (q : QSimplex n m.unop.len) :
    (nerve (th0.{v} n ⟶ thSucc q.i)).obj m where
  obj t :=
    { I := {c | c.down = 0 ∨ ∃ k ∈ q.S t, c.down = k.succ}
      left := Or.inl rfl
      right := Or.inr ⟨q.i, q.mem t, rfl⟩
      left_le _ _ := Fin.zero_le _
      le_right := by
        rintro c (h | ⟨k, hk, h⟩)
        · exact (show c.down ≤ q.i.succ from h ▸ Fin.zero_le _)
        · exact (show c.down ≤ q.i.succ from h ▸ Fin.succ_le_succ_iff.2 (q.le t k hk)) }
  map φ := ⟨⟨⟨by
    rintro c (h | ⟨k, hk, h⟩)
    exacts [Or.inl h, Or.inr ⟨k, q.mono (leOfHom φ) hk, h⟩]⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

section Normalize

variable {m : SimplexCategoryᵒᵖ} {a b : Th.{v} (n + 1)}

/-- The vertices `j` with `j + 1` on the `t`-th path of a chain. -/
def pos (c : (nerve (a ⟶ b)).obj m) (t : Fin (m.unop.len + 1)) : Set (Fin (n + 1)) :=
  {j | (⟨j.succ⟩ : ULift (Fin (n + 2))) ∈ (c.obj t).I}

lemma pos_mono (c : (nerve (a ⟶ b)).obj m) : Monotone (pos c) :=
  fun _ _ h _ hj ↦ (c.map (homOfLE h)).hom.down.down hj

lemma pred_mem_pos (c : (nerve (a ⟶ b)).obj m) (hb : b.as.down ≠ 0) (t : Fin (m.unop.len + 1)) :
    b.as.down.pred hb ∈ pos c t := by
  change (⟨(b.as.down.pred hb).succ⟩ : ULift (Fin (n + 2))) ∈ (c.obj t).I
  rw [Fin.succ_pred]
  exact (c.obj t).right

/-- The normal form of a chain of paths from `0` to `b ≠ 0`: cut it at its first vertex `k + 1`
after `0` (all its paths pass through `k + 1`), and keep the part from `0` to `k + 1`. In
`Path[Σ(Δⁿ)]` the rest is an identity, so this is the element of `Qⁿ = Φ(Δⁿ)` it represents. -/
noncomputable def normalize (c : (nerve (a ⟶ b)).obj m) (hb : b.as.down ≠ 0) :
    QSimplex n m.unop.len where
  i := sInf (pos c 0)
  S t := pos c t ∩ Set.Iic (sInf (pos c 0))
  mono _ _ h := Set.inter_subset_inter_left _ (pos_mono c h)
  zero := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨csInf_mem ⟨_, pred_mem_pos c hb 0⟩, Set.mem_Iic.2 le_rfl⟩,
      fun _ hk ↦ le_antisymm hk.2 (sInf_le hk.1)⟩
  le _ _ hk := hk.2

lemma pos_toChain (q : QSimplex n m.unop.len) (t : Fin (m.unop.len + 1)) :
    pos (toChain.{v} q) t = q.S t := by
  ext j
  refine ⟨?_, fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
  rintro (h | ⟨k, hk, h⟩)
  · exact absurd h (Fin.succ_ne_zero j)
  · exact (Fin.succ_injective _ h) ▸ hk

lemma normalize_toChain (q : QSimplex n m.unop.len) :
    normalize (toChain.{v} q) (Fin.succ_ne_zero q.i) = q := by
  have h : sInf (pos (toChain.{v} q) 0) = q.i := by rw [pos_toChain, q.zero, sInf_singleton]
  ext1
  · exact h
  · funext t
    change pos (toChain.{v} q) t ∩ Set.Iic (sInf (pos (toChain.{v} q) 0)) = q.S t
    rw [h, pos_toChain, Set.inter_eq_left]
    exact q.le t

lemma normalize_map (c : (nerve (a ⟶ b)).obj m) (hb : b.as.down ≠ 0) {m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') : normalize ((nerve (a ⟶ b)).map f c) hb = (normalize c hb).restrict f.unop := by
  have hne : (pos c (f.unop.toOrderHom 0)).Nonempty := ⟨_, pred_mem_pos c hb _⟩
  have hk : sInf (pos c 0) ∈ pos c (f.unop.toOrderHom 0) :=
    pos_mono c (Fin.zero_le _) (csInf_mem ⟨_, pred_mem_pos c hb 0⟩)
  have h : sInf (pos c (f.unop.toOrderHom 0) ∩ Set.Iic (sInf (pos c 0))) =
      sInf (pos c (f.unop.toOrderHom 0)) :=
    le_antisymm (sInf_le ⟨csInf_mem hne, sInf_le hk⟩) (sInf_le_sInf Set.inter_subset_left)
  ext1
  · exact h.symm
  · funext t
    change pos c (f.unop.toOrderHom t) ∩ Set.Iic (sInf (pos c (f.unop.toOrderHom 0))) =
      (pos c (f.unop.toOrderHom t) ∩ Set.Iic (sInf (pos c 0))) ∩
        Set.Iic (sInf (pos c (f.unop.toOrderHom 0) ∩ Set.Iic (sInf (pos c 0))))
    rw [h, Set.inter_assoc, Set.Iic_inter_Iic, inf_eq_right.2 (sInf_le hk)]

lemma normalize_union {d : Th.{v} (n + 1)} (x : (nerve (a ⟶ b)).obj m)
    (y : (nerve (b ⟶ d)).obj m) (hb : b.as.down ≠ 0) (hd : d.as.down ≠ 0) :
    normalize (union x y) hd = normalize x hb := by
  have hy (t) (j : Fin (n + 1)) (hj : j ∈ pos y t) : b.as.down.pred hb ≤ j := by
    rw [← Fin.succ_le_succ_iff, Fin.succ_pred]
    exact (y.obj t).left_le _ hj
  have hpos (t) : pos (union x y) t = pos x t ∪ pos y t := rfl
  have hmin : sInf (pos (union x y) 0) = sInf (pos x 0) := by
    rw [hpos]
    refine le_antisymm (sInf_le_sInf Set.subset_union_left) (le_sInf ?_)
    rintro j (hj | hj)
    · exact sInf_le hj
    · exact (sInf_le (pred_mem_pos x hb 0)).trans (hy 0 j hj)
  ext1
  · exact hmin
  · funext t
    change pos (union x y) t ∩ Set.Iic (sInf (pos (union x y) 0)) =
      pos x t ∩ Set.Iic (sInf (pos x 0))
    rw [hmin, hpos, Set.union_inter_distrib_right, Set.union_eq_left]
    rintro j ⟨hj, hjk⟩
    have : b.as.down.pred hb = j :=
      le_antisymm (hy t j hj) (hjk.trans (sInf_le (pred_mem_pos x hb 0)))
    exact ⟨this ▸ pred_mem_pos x hb t, hjk⟩

end Normalize

/-! ### Simplices of `Hom^L_{N^hc(C)}(X, Y)` -/

section HomL

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (X Y : C)

/-- The left-pinched morphism space `Hom^L_{N^hc(C)}(X, Y)` of the homotopy coherent nerve. -/
abbrev homLNerve : SSet.{max u v} := SSet.homL (SimplicialNerve C) (vertex X) (vertex Y)

variable {X Y} {m : SimplexCategoryᵒᵖ}

lemma homL_obj_zero (σ : (homLNerve X Y).obj (op ⦋n⦌)) : σ.1.obj (th0 n) = X :=
  congr_arg (fun E : Simplex C 0 ↦ E.obj ⟨⟨0⟩⟩) σ.2.1

lemma restr_comp_restr {p k l : ℕ} (g : ⦋p⦌ ⟶ ⦋k⦌) (f : ⦋k⦌ ⟶ ⦋l⦌) (E : Simplex C l) :
    restr (g ≫ f) E = restr g (restr f E) := by
  change (SimplicialNerve C).map (g ≫ f).op E =
    (SimplicialNerve C).map g.op ((SimplicialNerve C).map f.op E)
  rw [op_comp, Functor.map_comp]
  rfl

lemma σδ_apply {j : Fin (n + 2)} (hj : j ≠ 0) :
    (SimplexCategory.σ (0 : Fin (n + 1)) ≫ SimplexCategory.δ 0).toOrderHom j = j := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
  change (0 : Fin (n + 2)).succAbove ((0 : Fin (n + 1)).predAbove j.succ) = j.succ
  rw [Fin.succAbove_zero, Fin.predAbove_zero_succ]

/-- Away from `0`, a simplex of `Hom^L_{N^hc(C)}(X, Y)` is the identity of `Y`. -/
lemma homL_val_of_ne_zero (σ : (homLNerve X Y).obj (op ⦋n⦌)) {a b : Th.{v} (n + 1)}
    (ha : a.as.down ≠ 0) (c : (nerve (a ⟶ b)).obj m) : val σ.1 c = ⟨Y, Y, idS Y m⟩ := by
  have h₁ : restr (SimplexCategory.δ 0) σ.1 = constSimplex Y n :=
    σ.2.2.trans (constSimplex_vertex Y n)
  have h₂ : restr (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) σ.1 = constSimplex Y (n + 1) :=
    (restr_comp_restr _ _ σ.1).trans (by rw [h₁, restr_constSimplex])
  refine (val_restr_of_fix _ σ.1 c fun t w hw ↦ ULift.ext _ _ (σδ_apply fun h ↦ ha ?_)).symm.trans
    (by rw [h₂]; rfl)
  exact le_antisymm (h ▸ ((c.obj t).left_le w hw : a.as.down ≤ w.down)) (Fin.zero_le _)

lemma homL_obj_of_ne_zero (σ : (homLNerve X Y).obj (op ⦋n⦌)) {a : Th.{v} (n + 1)}
    (ha : a.as.down ≠ 0) : σ.1.obj a = Y :=
  congr_arg HSimplex.src (homL_val_of_ne_zero (m := op ⦋0⦌) σ ha ((eId SSet a).app _ PUnit.unit))

/-- The value of a simplex of `Hom^L_{N^hc(C)}(X, Y)` on a chain of paths from `0` only depends
on its normal form. -/
lemma homL_val (σ : (homLNerve X Y).obj (op ⦋n⦌)) {b : Th.{v} (n + 1)}
    (c : (nerve (th0 n ⟶ b)).obj m) (hb : b.as.down ≠ 0) :
    val σ.1 c = val σ.1 (toChain (normalize c hb)) := by
  set k := sInf (pos c 0)
  have pk (t) : k ∈ pos c t := pos_mono c (Fin.zero_le t) (csInf_mem ⟨_, pred_mem_pos c hb 0⟩)
  have hk0 : (th0 n).as ≤ (thSucc.{v} k).as := Fin.zero_le _
  have hkb : (thSucc.{v} k).as ≤ b.as := (c.obj 0).le_right _ (pk 0)
  have hu : union (sub (th0 n) (thSucc.{v} k) hk0 c) (sub (thSucc.{v} k) b hkb c) = c :=
    chain_ext fun t ↦
      (subI_union (c.obj t).I (pk t : (thSucc.{v} k).as ∈ (c.obj t).I) hk0 hkb).trans
      (subI_self _ (c.obj t).left
      (c.obj t).right fun w hw ↦ ⟨(c.obj t).left_le w hw, (c.obj t).le_right w hw⟩)
  refine (congr_arg (val σ.1) hu.symm).trans ((val_union _ _ _).trans
    ((congr_arg (HSimplex.hcomp _) (homL_val_of_ne_zero σ (Fin.succ_ne_zero k) _)).trans
      ((HSimplex.hcomp_id _ (homL_obj_of_ne_zero σ (Fin.succ_ne_zero k))).trans ?_)))
  refine val_congr _ rfl rfl _ _ fun t ↦ Set.ext fun x ↦ ⟨?_, ?_⟩
  · rintro (⟨hx, -, hxk⟩ | rfl | rfl)
    · by_cases h : x.down = 0
      · exact Or.inl h
      · refine Or.inr ⟨x.down.pred h, ⟨?_, ?_⟩, (Fin.succ_pred _ h).symm⟩
        · change (⟨(x.down.pred h).succ⟩ : ULift (Fin (n + 2))) ∈ (c.obj t).I
          rwa [Fin.succ_pred]
        · rw [Set.mem_Iic, ← Fin.succ_le_succ_iff, Fin.succ_pred]
          exact hxk
    · exact Or.inl rfl
    · exact Or.inr ⟨k, ⟨pk t, Set.mem_Iic.2 le_rfl⟩, rfl⟩
  · rintro (h | ⟨j, ⟨hj, hjk⟩, h⟩)
    · exact Or.inr (Or.inl (ULift.ext _ _ h))
    · obtain rfl : x = ⟨j.succ⟩ := ULift.ext _ _ h
      exact Or.inl ⟨hj, Fin.zero_le _, Fin.succ_le_succ_iff.2 hjk⟩

lemma normalize_toChain_map {m' : SimplexCategoryᵒᵖ} (q : QSimplex n m.unop.len) (f : m ⟶ m') :
    normalize ((nerve (th0 n ⟶ thSucc.{v} q.i)).map f (toChain q)) (Fin.succ_ne_zero q.i) =
      q.restrict f.unop := by
  rw [normalize_map, normalize_toChain]

/-- The map `Qⁿ ⟶ Hom_C(X, Y)` given by an `n`-simplex of `Hom^L_{N^hc(C)}(X, Y)`: evaluate the
simplicial functor `Path[n + 1] ⥤ C` on the chains `toChain q`. -/
noncomputable def toMap (σ : (homLNerve X Y).obj (op ⦋n⦌)) : Q.{v} n ⟶ sHom X Y :=
  mkHom (fun _ q ↦ val σ.1 (toChain q.down)) (fun _ _ ↦ homL_obj_zero σ)
    (fun _ _ ↦ homL_obj_of_ne_zero σ (Fin.succ_ne_zero _)) fun _ _ f q ↦
      (congr_arg (fun r ↦ val σ.1 (toChain r)) (normalize_toChain_map q.down f)).symm.trans
        ((homL_val σ _ _).symm.trans (val_map _ f _))

lemma mk_toMap_app (σ : (homLNerve X Y).obj (op ⦋n⦌)) (q : (Q.{v} n).obj m) :
    (⟨X, Y, (toMap σ).app m q⟩ : HSimplex C m) = val σ.1 (toChain q.down) :=
  mk_mkHom_app _ _ _ _ q

variable (X Y) in
/-- The objects of the simplicial functor `Path[n + 1] ⥤ C` given by a map `Qⁿ ⟶ Hom_C(X, Y)`. -/
noncomputable def ofMapObj (a : Th.{v} (n + 1)) : C := if a.as.down = 0 then X else Y

/-- The values of the simplicial functor `Path[n + 1] ⥤ C` given by `g : Qⁿ ⟶ Hom_C(X, Y)`: the
identity of `X` on `Hom(0, 0)`, `g` of the normal form on `Hom(0, b)`, and the identity of `Y`
elsewhere. -/
noncomputable def ofMapVal (g : Q.{v} n ⟶ sHom X Y) {a b : Th.{v} (n + 1)}
    (c : (nerve (a ⟶ b)).obj m) : HSimplex C m :=
  if a.as.down = 0 then
    if hb : b.as.down = 0 then ⟨X, X, idS X m⟩ else ⟨X, Y, g.app m ⟨normalize c hb⟩⟩
  else ⟨Y, Y, idS Y m⟩

section OfMap

variable (g : Q.{v} n ⟶ sHom X Y) {a b d : Th.{v} (n + 1)}

lemma ofMapVal_zero_zero (c : (nerve (a ⟶ b)).obj m) (ha : a.as.down = 0) (hb : b.as.down = 0) :
    ofMapVal g c = ⟨X, X, idS X m⟩ := by
  rw [ofMapVal, ite_eq_left ha, dite_eq_left hb]

lemma ofMapVal_of_ne_zero (c : (nerve (a ⟶ b)).obj m) (ha : a.as.down ≠ 0) :
    ofMapVal g c = ⟨Y, Y, idS Y m⟩ := by
  rw [ofMapVal, ite_eq_right ha]

lemma ne_zero_of_chain (c : (nerve (a ⟶ b)).obj m) (ha : a.as.down ≠ 0) : b.as.down ≠ 0 :=
  fun h ↦ ha (le_antisymm (h ▸ ((c.obj 0).left_le _ (c.obj 0).right : a.as.down ≤ b.as.down))
    (Fin.zero_le _))

lemma ofMapVal_src (c : (nerve (a ⟶ b)).obj m) : (ofMapVal g c).src = ofMapObj X Y a := by
  unfold ofMapVal ofMapObj
  split_ifs <;> rfl

lemma ofMapVal_tgt (c : (nerve (a ⟶ b)).obj m) : (ofMapVal g c).tgt = ofMapObj X Y b := by
  unfold ofMapVal ofMapObj
  split_ifs with ha hb hb' <;> first | rfl | exact absurd hb' (ne_zero_of_chain c ha)

lemma ofMapVal_map (c : (nerve (a ⟶ b)).obj m) {m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') :
    ofMapVal g ((nerve (a ⟶ b)).map f c) = (ofMapVal g c).map f := by
  unfold ofMapVal
  split_ifs with ha hb
  · exact congr_arg (HSimplex.mk _ _) (idS_map X f).symm
  · refine congr_arg (HSimplex.mk _ _) ((congr_arg (g.app m') (congr_arg ULift.up
      (normalize_map c hb f))).trans (NatTrans.naturality_apply g f _))
  · exact congr_arg (HSimplex.mk _ _) (idS_map Y f).symm

lemma ofMapVal_id (a : Th.{v} (n + 1)) :
    ofMapVal g ((eId SSet a).app m PUnit.unit) =
      ⟨ofMapObj X Y a, ofMapObj X Y a, idS (ofMapObj X Y a) m⟩ := by
  unfold ofMapVal
  split_ifs with ha
  · exact HSimplex.mk_idS_congr (ite_eq_left ha).symm m
  · exact HSimplex.mk_idS_congr (ite_eq_right ha).symm m

lemma ofMapVal_union (x : (nerve (a ⟶ b)).obj m) (y : (nerve (b ⟶ d)).obj m) :
    ofMapVal g (union x y) = (ofMapVal g x).hcomp (ofMapVal g y) := by
  by_cases ha : a.as.down = 0
  · by_cases hb : b.as.down = 0
    · obtain rfl : a = b := by
        obtain ⟨⟨a⟩⟩ := a
        obtain ⟨⟨b⟩⟩ := b
        obtain rfl : a = b := ha.trans hb.symm
        rfl
      rw [chain_eq_id x, id_union]
      have hx : ofMapVal g ((eId SSet a).app m PUnit.unit) = ⟨X, X, idS X m⟩ := by
        rw [ofMapVal, ite_eq_left ha, dite_eq_left ha]
      rw [hx, HSimplex.id_hcomp _ ((ofMapVal_src g y).trans (ite_eq_left ha))]
    · have hd := ne_zero_of_chain y hb
      rw [ofMapVal, ite_eq_left ha, dite_eq_right hd, ofMapVal, ite_eq_left ha, dite_eq_right hb,
        ofMapVal, ite_eq_right hb,
        HSimplex.hcomp_id _ rfl, normalize_union x y hb hd]
  · have hb := ne_zero_of_chain x ha
    rw [ofMapVal, ite_eq_right ha, ofMapVal, ite_eq_right ha, ofMapVal, ite_eq_right hb,
      HSimplex.hcomp_mk, idS_comp]

variable (a b) in
/-- The maps on hom-objects of `ofMap g`. -/
noncomputable def ofMapHom : nerve (a ⟶ b) ⟶ sHom (ofMapObj X Y a) (ofMapObj X Y b) :=
  mkHom (fun _ c ↦ ofMapVal g c) (fun _ c ↦ ofMapVal_src g c) (fun _ c ↦ ofMapVal_tgt g c)
    fun _ _ f c ↦ ofMapVal_map g c f

lemma mk_ofMapHom_app (c : (nerve (a ⟶ b)).obj m) :
    (⟨ofMapObj X Y a, ofMapObj X Y b, (ofMapHom g a b).app m c⟩ : HSimplex C m) = ofMapVal g c :=
  mk_mkHom_app _ _ _ _ c

/-- The `(n + 1)`-simplex of `N^hc(C)` given by a map `g : Qⁿ ⟶ Hom_C(X, Y)`. -/
noncomputable def ofMap : Simplex C (n + 1) where
  obj := ofMapObj X Y
  map := ofMapHom g
  map_id a := by
    ext m ⟨⟩
    exact HSimplex.mk_injective ((mk_ofMapHom_app g _).trans (ofMapVal_id g a))
  map_comp a b d := by
    ext m ⟨x, y⟩
    exact HSimplex.mk_injective ((mk_ofMapHom_app g _).trans ((ofMapVal_union g x y).trans
      ((congr_arg₂ HSimplex.hcomp (mk_ofMapHom_app g x).symm
        (mk_ofMapHom_app g y).symm).trans (HSimplex.hcomp_mk _ _))))

lemma val_ofMap (c : (nerve (a ⟶ b)).obj m) : val (ofMap g) c = ofMapVal g c :=
  mk_ofMapHom_app g c

lemma ofMap_mem :
    (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (ofMap g) = vertex X ∧
      (SimplicialNerve C).map (SimplexCategory.δ 0).op (ofMap g) =
        (SimplicialNerve C).constSimplex (vertex Y) n := by
  refine ⟨eq_of_val fun a b m c ↦ ?_, (eq_of_val fun a b m c ↦ ?_).trans
    (constSimplex_vertex Y n).symm⟩
  · change val (ofMap g) ((thickMap (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) a b).app m c) = _
    exact (val_ofMap g _).trans (ofMapVal_zero_zero g _ rfl rfl)
  · change val (ofMap g) ((thickMap (SimplexCategory.δ 0) a b).app m c) = _
    exact (val_ofMap g _).trans (ofMapVal_of_ne_zero g _ (Fin.succAbove_ne 0 _))

end OfMap

/-- **Morphism spaces in the homotopy coherent nerve** (Kerodon Corollary 4.6.7.16 for
`K = Δⁿ`): `n`-simplices of `Hom^L_{N^hc(C)}(X, Y)` are maps `Qⁿ ⟶ Hom_C(X, Y)`, where
`Qⁿ = Φ(Δⁿ)` (Kerodon Remark 4.6.7.20). -/
@[kerodon 01LQ]
noncomputable def homLEquiv : (homLNerve X Y).obj (op ⦋n⦌) ≃ (Q.{v} n ⟶ sHom X Y) where
  toFun := toMap
  invFun g := ⟨ofMap g, ofMap_mem g⟩
  left_inv σ := Subtype.ext <| eq_of_val fun a b m c ↦ (val_ofMap _ c).trans <| by
    unfold ofMapVal
    split_ifs with ha hb
    · obtain rfl : a = b := by
        obtain ⟨⟨a⟩⟩ := a
        obtain ⟨⟨b⟩⟩ := b
        obtain rfl : a = b := ha.trans hb.symm
        rfl
      obtain rfl : a = th0 n := by
        obtain ⟨⟨a⟩⟩ := a
        obtain rfl : a = 0 := ha
        rfl
      rw [chain_eq_id c]
      exact ((congr_arg (HSimplex.mk _ _) (map_idS σ.1 _ m)).trans
        (HSimplex.mk_idS_congr (homL_obj_zero σ) m)).symm
    · obtain rfl : a = th0 n := by
        obtain ⟨⟨a⟩⟩ := a
        obtain rfl : a = 0 := ha
        rfl
      exact (mk_toMap_app σ _).trans (homL_val σ c hb).symm
    · exact (homL_val_of_ne_zero σ ha c).symm
  right_inv g := by
    ext m q : 4
    refine HSimplex.mk_injective ((mk_toMap_app _ q).trans ((val_ofMap g _).trans ?_))
    rw [ofMapVal, ite_eq_left rfl, dite_eq_right (Fin.succ_ne_zero _), normalize_toChain]
    rfl

lemma toMap_map {n' : ℕ} (α : ⦋n'⦌ ⟶ ⦋n⦌) (σ : (homLNerve X Y).obj (op ⦋n⦌)) :
    toMap ((homLNerve X Y).map α.op σ) = QFunctor.map α ≫ toMap σ := by
  ext m q : 4
  refine HSimplex.mk_injective ((mk_toMap_app _ q).trans
    (Eq.trans ?_ (mk_toMap_app σ _).symm))
  refine val_congr σ.1 rfl rfl _ _ fun t ↦ Set.ext fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw | ⟨k, hk, hw'⟩, rfl⟩
    · exact Or.inl (by rw [show w = ⟨0⟩ from ULift.ext _ _ hw]; rfl)
    · refine Or.inr ⟨α.toOrderHom k, ⟨k, hk, rfl⟩, ?_⟩
      rw [show w = ⟨k.succ⟩ from ULift.ext _ _ hw']
      rfl
  · rintro (hx | ⟨_, ⟨k, hk, rfl⟩, hx⟩)
    · exact ⟨⟨0⟩, Or.inl rfl, ULift.ext _ _ hx.symm⟩
    · exact ⟨⟨k.succ⟩, Or.inr ⟨k, hk, rfl⟩, ULift.ext _ _ hx.symm⟩

variable (X Y) in
/-- **The left-pinched morphism spaces of the homotopy coherent nerve** (Kerodon Corollary
4.6.7.16 and Remark 4.6.7.20): `Hom^L_{N^hc(C)}(X, Y) ≅ Sing^Q(Hom_C(X, Y))`. -/
@[kerodon 01LQ]
noncomputable def homLIso :
    homLNerve X Y ≅ SSet.uliftFunctor.{u, v}.obj (singQ (sHom X Y)) :=
  NatIso.ofComponents (fun n ↦ (homLEquiv.trans Equiv.ulift.symm).toIso) fun {n n'} f ↦ by
    ext σ : 3
    exact congr_arg ULift.up (toMap_map f.unop σ)

/-- The unique `m`-simplex of `Q⁰`. -/
def _root_.SSet.QSimplex.unique (m : ℕ) : QSimplex 0 m where
  i := 0
  S _ := {0}
  mono _ _ _ := le_rfl
  zero := rfl
  le _ k _ := (Subsingleton.elim (α := Fin 1) k 0).le

lemma _root_.SSet.QSimplex.eq_unique {m : ℕ} (q : QSimplex 0 m) : q = QSimplex.unique m := by
  ext1
  · exact Subsingleton.elim (α := Fin 1) _ _
  · funext t
    exact Set.eq_singleton_iff_unique_mem.2
      ⟨(Subsingleton.elim (α := Fin 1) q.i 0) ▸ q.mem t,
        fun k _ ↦ Subsingleton.elim (α := Fin 1) k 0⟩

variable (B : SSet.{v}) in
/-- `Q⁰ = Φ(Δ⁰) ≅ Δ⁰` (Kerodon Example 4.6.7.11): maps `Q⁰ ⟶ B` are the vertices of `B`. -/
@[kerodon 01LK]
noncomputable def QZeroEquiv : (Q.{v} 0 ⟶ B) ≃ B _⦋0⦌ where
  toFun g := g.app (op ⦋0⦌) ⟨QSimplex.unique 0⟩
  invFun b :=
    { app m := TypeCat.ofHom fun _ ↦ B.map (SimplexCategory.const m.unop ⦋0⦌ 0).op b
      naturality _ _ f := by
        ext
        change B.map (SimplexCategory.const _ ⦋0⦌ 0).op b =
          B.map f (B.map (SimplexCategory.const _ ⦋0⦌ 0).op b)
        rw [← Functor.map_comp_apply]
        rfl }
  left_inv g := by
    ext m q : 4
    obtain ⟨q⟩ := q
    have hq : (⟨q⟩ : (Q.{v} 0).obj m) =
        (Q.{v} 0).map (SimplexCategory.const m.unop ⦋0⦌ 0).op ⟨QSimplex.unique 0⟩ :=
      congr_arg ULift.up ((q.eq_unique).trans (QSimplex.eq_unique _).symm)
    change _ = g.app m ⟨q⟩
    rw [hq]
    exact (NatTrans.naturality_apply g _ _).symm
  right_inv b := by
    change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _,
      op_id, Functor.map_id_apply]

/-- **The edges of `N^hc(C)` from `X` to `Y` are the morphisms `X ⟶ Y`** (Kerodon Example
2.4.3.9): the vertices of `Hom^L_{N^hc(C)}(X, Y)` are the vertices of `Hom_C(X, Y)`. -/
@[kerodon 00KW]
noncomputable def edgeEquiv : (homLNerve X Y).obj (op ⦋0⦌) ≃ (X ⟶ Y) :=
  homLEquiv.trans ((QZeroEquiv _).trans ((SSet.unitHomEquiv _).symm.trans
    (EnrichedOrdinaryCategory.homEquiv (V := SSet)).symm))

end HomL

end CategoryTheory.SimplicialNerve
