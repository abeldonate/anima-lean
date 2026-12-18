import AnimaLean.ForMathlib.AlgebraicTopology.SimplexCategory.Basic
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve.HornPath

universe v

open CategoryTheory Simplicial SimplicialCategory SimplicialThickening SimplicialNerve SSet
  SSet.Thickening

namespace CategoryTheory.CordierPorter

variable {n : ℕ} {i : Fin (n + 3)} {m m' : SimplexCategoryᵒᵖ}

/-! ### Generators of `Path[Λ[n + 2, i]]` -/

/-- The generator `ι ⟨τ, c⟩` of `Path[Λ[n + 2, i]]`, with its endpoints. -/
abbrev gen {p : ℕ} (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌) {a b : Th.{v} p}
    (c : (nerve (a ⟶ b)).obj m) : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m :=
  ⟨_, _, ι ⟨τ, c, rfl, rfl⟩⟩

lemma gen_restr {p p' : ℕ} (θ : ⦋p'⦌ ⟶ ⦋p⦌) (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌)
    {a b : Th.{v} p'} (c : (nerve (a ⟶ b)).obj m) :
    gen ((Λ[n + 2, i] : SSet.{v}).map θ.op τ) c = gen τ ((thickMap θ a b).app m c) :=
  (mk_ι ⟨_, c, vertex_map θ τ a, vertex_map θ τ b⟩).symm.trans
    (congr_arg (HSimplex.mk _ _) (ι_restr θ τ c _ _ rfl rfl))

lemma gen_congr {p : ℕ} (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌) {a b a' b' : Th.{v} p}
    (ha : a = a') (hb : b = b') (c : (nerve (a ⟶ b)).obj m) (c' : (nerve (a' ⟶ b')).obj m)
    (h : ∀ t, (c.obj t).I = (c'.obj t).I) : gen τ c = gen τ c' := by
  subst ha hb
  rw [chain_ext h]

lemma gen_comp {p : ℕ} (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌) {a b d : Th.{v} p}
    (c : (nerve (a ⟶ b)).obj m) (c' : (nerve (b ⟶ d)).obj m) :
    (gen τ c).hcomp (gen τ c') = gen τ (union c c') :=
  (HSimplex.hcomp_mk _ _).trans (congr_arg (HSimplex.mk _ _) (ι_comp τ c c' rfl rfl rfl))

lemma gen_id {p : ℕ} (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌) (a : Th.{v} p) :
    gen τ ((eId SSet a).app m PUnit.unit) =
      ⟨vertex _ τ a, vertex _ τ a, idS (C := Thickening (Λ[n + 2, i] : SSet.{v})) _ m⟩ :=
  congr_arg (HSimplex.mk _ _) (ι_id τ a rfl)

lemma gen_map {p : ℕ} (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌) {a b : Th.{v} p}
    (c : (nerve (a ⟶ b)).obj m) (f : m ⟶ m') :
    (gen τ c).map f = gen τ ((nerve (a ⟶ b)).map f c) :=
  congr_arg (HSimplex.mk _ _) (P.mapHom_ι f _)

/-! ### The comparison functor `Path[Λ] ⥤ Path[n + 2]` -/

variable (n i) in
/-- The simplicial functor `Path[Λ[n + 2, i]] ⥤ Path[Δ[n + 2]] ≅ Path[n + 2]`. -/
noncomputable abbrev J :
    EnrichedFunctor SSet.{v} (Thickening (Λ[n + 2, i] : SSet.{v})) (Th.{v} (n + 2)) :=
  (Thickening.map Λ[n + 2, i].ι).comp SSet (toTh (n + 2))

/-- The image under `J` of a hom-simplex of `Path[Λ]`. -/
noncomputable abbrev Jh (s : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m) :
    HSimplex (Th.{v} (n + 2)) m :=
  hval (J n i) s.s

lemma Jh_ι {x y : (Λ[n + 2, i] : SSet.{v}) _⦋0⦌} (g : Gen _ m x y) :
    Jh (⟨x, y, ι g⟩ : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m) =
      val (restr (stdSimplex.objEquiv g.σ.1) (EnrichedFunctor.id SSet _)) g.c := by
  change hval (toTh (n + 2)) ((P.push Λ[n + 2, i].ι m).map (ι g)) = _
  rw [P.push_ι]
  exact hval_toTh_ι _ _

lemma Jh_gen {p : ℕ} (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌) {a b : Th.{v} p}
    (c : (nerve (a ⟶ b)).obj m) :
    Jh (gen τ c) = val (restr (stdSimplex.objEquiv τ.1) (EnrichedFunctor.id SSet _)) c :=
  Jh_ι _

lemma Jh_hcomp (u w : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m) (h : u.tgt = w.src) :
    Jh (u.hcomp w) = (Jh u).hcomp (Jh w) := by
  obtain ⟨x, y, p⟩ := u
  obtain ⟨y', z, q⟩ := w
  obtain rfl : y = y' := h
  rw [HSimplex.hcomp_mk]
  exact hval_comp (J n i) p q

/-! ### Vertices and collapse simplices -/

variable (i) in
/-- The vertex `a` of `[n + 2]`, as a vertex of the horn (every vertex lies in the horn). -/
def vx (a : Th.{v} (n + 2)) : (Λ[n + 2, i] : SSet.{v}) _⦋0⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a.as.down), by
    rw [horn_obj_zero]
    trivial⟩

lemma vertex_eq_vx {p : ℕ} (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌) (a : Th.{v} p) :
    vertex _ τ a = vx i ⟨⟨(stdSimplex.objEquiv τ.1).toOrderHom a.as.down⟩⟩ :=
  Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

lemma vx_J (x : (Λ[n + 2, i] : SSet.{v}) _⦋0⦌) : vx i ((J n i).obj x) = x :=
  Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

/-- A chain of paths avoids the vertex `j` of `[n + 2]`. -/
def Avoids {a b : Th.{v} (n + 2)} (c : (nerve (a ⟶ b)).obj m) (j : Fin (n + 3)) : Prop :=
  ∀ t, (⟨j⟩ : ULift (Fin (n + 3))) ∉ (c.obj t).I

lemma Avoids.src_ne {a b : Th.{v} (n + 2)} {c : (nerve (a ⟶ b)).obj m} {j : Fin (n + 3)}
    (h : Avoids c j) : a.as.down ≠ j := fun e ↦ h 0 (e ▸ (c.obj 0).left)

lemma Avoids.tgt_ne {a b : Th.{v} (n + 2)} {c : (nerve (a ⟶ b)).obj m} {j : Fin (n + 3)}
    (h : Avoids c j) : b.as.down ≠ j := fun e ↦ h 0 (e ▸ (c.obj 0).right)

variable (i) in
/-- The simplex `[n + 2] → [n + 2]` of the horn which avoids `j` and `k` and fixes the other
vertices (`SimplexCategory.collapse`); it lies in the horn since it misses `j ≠ i`. -/
noncomputable def rj (j k : Fin (n + 3)) (hj : j ≠ i) : (Λ[n + 2, i] : SSet.{v}) _⦋n + 2⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.collapse j k),
    (mem_horn_iff_notMem_range _ _).2
      ⟨j, hj, fun ⟨t, ht⟩ ↦ (SimplexCategory.collapse_ne j k t).1 ht⟩⟩

/-- The face generator: a chain of paths avoiding `j ≠ i`, as a morphism of `Path[Λ]` coming from
the face opposite `j`. -/
noncomputable abbrev G (j : Fin (n + 3)) (hj : j ≠ i) {a b : Th.{v} (n + 2)}
    (c : (nerve (a ⟶ b)).obj m) : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m :=
  gen (rj i j j hj) c

lemma G_src (j : Fin (n + 3)) (hj : j ≠ i) {a b : Th.{v} (n + 2)} (c : (nerve (a ⟶ b)).obj m)
    (h : a.as.down ≠ j) : (G j hj c).src = vx i a :=
  (vertex_eq_vx _ _).trans (congr_arg (vx i) (th_ext (SimplexCategory.collapse_apply h h)))

lemma G_tgt (j : Fin (n + 3)) (hj : j ≠ i) {a b : Th.{v} (n + 2)} (c : (nerve (a ⟶ b)).obj m)
    (h : b.as.down ≠ j) : (G j hj c).tgt = vx i b :=
  (vertex_eq_vx _ _).trans (congr_arg (vx i) (th_ext (SimplexCategory.collapse_apply h h)))

lemma G_comp (j : Fin (n + 3)) (hj : j ≠ i) {a b d : Th.{v} (n + 2)} (c : (nerve (a ⟶ b)).obj m)
    (c' : (nerve (b ⟶ d)).obj m) : (G j hj c).hcomp (G j hj c') = G j hj (union c c') :=
  gen_comp _ c c'

lemma G_id (j : Fin (n + 3)) (hj : j ≠ i) (a : Th.{v} (n + 2)) :
    G j hj ((eId SSet a).app m PUnit.unit) =
      ⟨vertex _ (rj i j j hj) a, vertex _ (rj i j j hj) a,
        idS (C := Thickening (Λ[n + 2, i] : SSet.{v})) _ m⟩ :=
  gen_id _ a

lemma G_map (j : Fin (n + 3)) (hj : j ≠ i) {a b : Th.{v} (n + 2)} (c : (nerve (a ⟶ b)).obj m)
    (f : m ⟶ m') : (G j hj c).map f = G j hj ((nerve (a ⟶ b)).map f c) :=
  gen_map _ c f

/-- An endomorphism of `[n + 2]` fixes all the vertices of a chain of paths. -/
def Fixes (θ : ⦋n + 2⦌ ⟶ ⦋n + 2⦌) {a b : Th.{v} (n + 2)} (c : (nerve (a ⟶ b)).obj m) : Prop :=
  ∀ t, ∀ w ∈ (c.obj t).I, uf.{v} θ w = w

lemma fixes_collapse {j k : Fin (n + 3)} {a b : Th.{v} (n + 2)} {c : (nerve (a ⟶ b)).obj m}
    (hj : Avoids c j) (hk : Avoids c k) : Fixes (SimplexCategory.collapse j k) c :=
  fun t _ hw ↦ ULift.ext _ _ (SimplexCategory.collapse_apply (fun e ↦ hj t (e ▸ hw))
    (fun e ↦ hk t (e ▸ hw)))

lemma gen_thickMap_of_fixes (τ : (Λ[n + 2, i] : SSet.{v}) _⦋n + 2⦌)
    {θ : ⦋n + 2⦌ ⟶ ⦋n + 2⦌} {a b : Th.{v} (n + 2)} {c : (nerve (a ⟶ b)).obj m}
    (h : Fixes θ c) : gen τ ((thickMap θ a b).app m c) = gen τ c :=
  gen_congr τ (congr_arg SimplicialThickening.mk (h 0 _ (c.obj 0).left))
    (congr_arg SimplicialThickening.mk (h 0 _ (c.obj 0).right)) _ _ fun t ↦
      (Set.image_congr (h t)).trans (Set.image_id _)

lemma Jh_G (j : Fin (n + 3)) (hj : j ≠ i) {a b : Th.{v} (n + 2)} (c : (nerve (a ⟶ b)).obj m)
    (h : Avoids c j) : Jh (G j hj c) = ⟨a, b, c⟩ :=
  (Jh_gen _ c).trans (val_restr_of_fix _ _ c (fixes_collapse h h))

lemma map_rj {p : ℕ} (j : Fin (n + 3)) (hj : j ≠ i) (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌)
    (hτ : ∀ t, (stdSimplex.objEquiv τ.1).toOrderHom t ≠ j) :
    (Λ[n + 2, i] : SSet.{v}).map (stdSimplex.objEquiv τ.1 : ⦋p⦌ ⟶ ⦋n + 2⦌).op (rj i j j hj) = τ :=
  Subtype.ext <| (stdSimplex.map_objEquiv_symm _ _).trans <| by
    rw [Quiver.Hom.unop_op, SimplexCategory.comp_collapse _ fun t ↦ ⟨hτ t, hτ t⟩]
    exact Equiv.symm_apply_apply _ _

/-- A generator of `Path[Λ]` on a simplex `τ` avoiding `j ≠ i` is the face generator of its
image. -/
lemma G_thickMap {p : ℕ} (j : Fin (n + 3)) (hj : j ≠ i) (τ : (Λ[n + 2, i] : SSet.{v}) _⦋p⦌)
    (hτ : ∀ t, (stdSimplex.objEquiv τ.1).toOrderHom t ≠ j) {a b : Th.{v} p}
    (c : (nerve (a ⟶ b)).obj m) :
    G j hj ((thickMap (stdSimplex.objEquiv τ.1 : ⦋p⦌ ⟶ ⦋n + 2⦌) a b).app m c) = gen τ c :=
  (gen_restr _ (rj i j j hj) c).symm.trans (by rw [map_rj j hj τ hτ])

lemma G_eq_gen (j : Fin (n + 3)) (hj : j ≠ i) (τ : (Λ[n + 2, i] : SSet.{v}) _⦋n + 2⦌)
    (hτ : ∀ t, (stdSimplex.objEquiv τ.1).toOrderHom t ≠ j) {a b : Th.{v} (n + 2)}
    {c : (nerve (a ⟶ b)).obj m} (hc : Fixes (stdSimplex.objEquiv τ.1) c) : G j hj c = gen τ c :=
  (gen_thickMap_of_fixes _ hc).symm.trans (G_thickMap j hj τ hτ c)

/-- The face generators of a chain avoiding two vertices `j, k ≠ i` agree: both come from the
face opposite `j` and `k`. -/
lemma G_compat {j k : Fin (n + 3)} (hj : j ≠ i) (hk : k ≠ i) {a b : Th.{v} (n + 2)}
    {c : (nerve (a ⟶ b)).obj m} (hcj : Avoids c j) (hck : Avoids c k) : G j hj c = G k hk c :=
  (G_eq_gen j hj (rj i j k hj) (fun t ↦ (SimplexCategory.collapse_ne j k t).1)
    (fixes_collapse hcj hck)).trans
    (G_eq_gen k hk (rj i j k hj) (fun t ↦ (SimplexCategory.collapse_ne j k t).2)
      (fixes_collapse hcj hck)).symm

lemma avoids_thickMap {p : ℕ} {j : Fin (n + 3)} (θ : ⦋p⦌ ⟶ ⦋n + 2⦌)
    (hθ : ∀ t, θ.toOrderHom t ≠ j) {a b : Th.{v} p} (c : (nerve (a ⟶ b)).obj m) :
    Avoids ((thickMap θ a b).app m c) j :=
  fun _ ⟨w, _, e⟩ ↦ hθ w.down (congr_arg ULift.down e)

/-! ### Splitting a chain at a pinch vertex -/

section Split

variable {a b : Th.{v} (n + 2)}

lemma avoids_of_lt_src (c : (nerve (a ⟶ b)).obj m) {j : Fin (n + 3)} (h : j < a.as.down) :
    Avoids c j :=
  fun t hw ↦ absurd ((c.obj t).left_le _ hw : a.as.down ≤ j) (not_le.2 h)

lemma avoids_of_tgt_lt (c : (nerve (a ⟶ b)).obj m) {j : Fin (n + 3)} (h : b.as.down < j) :
    Avoids c j :=
  fun t hw ↦ absurd ((c.obj t).le_right _ hw : j ≤ b.as.down) (not_le.2 h)

lemma avoids_sub {a' b' : Th.{v} (n + 2)} (h : a'.as ≤ b'.as) {c : (nerve (a ⟶ b)).obj m}
    {j : Fin (n + 3)} (hc : Avoids c j) (ha : a'.as.down ≠ j) (hb : b'.as.down ≠ j) :
    Avoids (sub a' b' h c) j :=
  fun t hw ↦ subI_ne hw (hc t) (fun e ↦ ha (congr_arg ULift.down e))
    (fun e ↦ hb (congr_arg ULift.down e)) rfl

/-- A vertex `k` strictly between the endpoints which lies on all the paths of the chain: the
chain is the composite of its parts before and after `k`. -/
def IsPinch (c : (nerve (a ⟶ b)).obj m) (k : Fin (n + 3)) : Prop :=
  a.as.down < k ∧ k < b.as.down ∧ ∀ t, (⟨k⟩ : ULift (Fin (n + 3))) ∈ (c.obj t).I

variable {c : (nerve (a ⟶ b)).obj m} {k : Fin (n + 3)}

lemma IsPinch.ne_zero (hk : IsPinch c k) : k ≠ 0 :=
  (lt_of_le_of_lt (Fin.zero_le _) hk.1).ne'

lemma IsPinch.ne_last (hk : IsPinch c k) : k ≠ Fin.last _ :=
  (lt_of_lt_of_le hk.2.1 (Fin.le_last _)).ne

lemma IsPinch.map (hk : IsPinch c k) (f : m ⟶ m') : IsPinch ((nerve (a ⟶ b)).map f c) k :=
  ⟨hk.1, hk.2.1, fun _ ↦ hk.2.2 _⟩

lemma union_sub_sub (hk : IsPinch c k) :
    union (sub a (pt n k) hk.1.le c) (sub (pt n k) b hk.2.1.le c) = c :=
  chain_ext fun t ↦ (subI_union _ (hk.2.2 t) hk.1.le hk.2.1.le).trans
    (subI_self _ (c.obj t).left (c.obj t).right
      fun w hw ↦ ⟨(c.obj t).left_le w hw, (c.obj t).le_right w hw⟩)

lemma sub_sub_union {k' : Fin (n + 3)} (hk : IsPinch c k) (hkk' : k < k') (hk' : IsPinch c k') :
    sub a (pt n k') hk'.1.le c =
      union (sub a (pt n k) hk.1.le c) (sub (pt n k) (pt n k') hkk'.le c) :=
  chain_ext fun t ↦ (subI_union _ (hk.2.2 t) hk.1.le hkk'.le).symm

lemma sub_union_sub {k' : Fin (n + 3)} (hk : IsPinch c k) (hkk' : k < k') (hk' : IsPinch c k') :
    sub (pt n k) b hk.2.1.le c =
      union (sub (pt n k) (pt n k') hkk'.le c) (sub (pt n k') b hk'.2.1.le c) :=
  chain_ext fun t ↦ (subI_union _ (hk'.2.2 t) hkk'.le hk'.2.1.le).symm

end Split

/-! ### The normal form -/

section NormalForm

variable (h0 : 0 < i) (hn : i < Fin.last (n + 2))
include h0 hn

variable {a b : Th.{v} (n + 2)}

/-- The composite of the face generators of the two halves of a chain split at a pinch `k`: the
first half avoids `n + 2`, the second avoids `0`. -/
noncomputable def split (c : (nerve (a ⟶ b)).obj m) (k : Fin (n + 3)) (hk : IsPinch c k) :
    HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m :=
  (G (Fin.last _) hn.ne' (sub a (pt n k) hk.1.le c)).hcomp (G 0 h0.ne (sub (pt n k) b hk.2.1.le c))

open Classical in
/-- **The normal form** of a chain of paths in `hornHom` as a morphism of `Path[Λ[n + 2, i]]`:
the face generator if the chain avoids some vertex `j ≠ i`, and otherwise the composite of the
face generators of its two halves at a pinch vertex. (The last case is junk.) -/
noncomputable def N (c : (nerve (a ⟶ b)).obj m) :
    HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m :=
  if h : ∃ j, ∃ _ : j ≠ i, Avoids c j then G h.choose h.choose_spec.choose c
  else if h' : ∃ k, IsPinch c k then split h0 hn c h'.choose h'.choose_spec
  else G 0 h0.ne c

lemma N_of_avoids {c : (nerve (a ⟶ b)).obj m} {j : Fin (n + 3)} (hj : j ≠ i) (hc : Avoids c j) :
    N h0 hn c = G j hj c := by
  have h : ∃ j, ∃ hj : j ≠ i, Avoids c j := ⟨j, hj, hc⟩
  rw [N, dite_eq_left h]
  exact G_compat _ hj h.choose_spec.choose_spec hc

lemma split_eq_G {c : (nerve (a ⟶ b)).obj m} {j k : Fin (n + 3)} (hj : j ≠ i) (hc : Avoids c j)
    (hk : IsPinch c k) : split h0 hn c k hk = G j hj c := by
  have hkj : k ≠ j := fun e ↦ hc 0 (e ▸ hk.2.2 0)
  rw [split, G_compat hn.ne' hj (avoids_of_tgt_lt _ (lt_of_le_of_ne (Fin.le_last _) hk.ne_last))
      (avoids_sub _ hc hc.src_ne hkj),
    G_compat h0.ne hj (avoids_of_lt_src _ (lt_of_le_of_ne (Fin.zero_le _) hk.ne_zero.symm))
      (avoids_sub _ hc hkj hc.tgt_ne), G_comp, union_sub_sub hk]

lemma split_eq_split_of_lt {c : (nerve (a ⟶ b)).obj m} {k k' : Fin (n + 3)} (hk : IsPinch c k)
    (hk' : IsPinch c k') (hkk' : k < k') : split h0 hn c k hk = split h0 hn c k' hk' := by
  have hm : Avoids (sub (pt n k) (pt n k') hkk'.le c) (Fin.last _) :=
    avoids_of_tgt_lt _ (lt_of_le_of_ne (Fin.le_last _) hk'.ne_last)
  have hm' : Avoids (sub (pt n k) (pt n k') hkk'.le c) 0 :=
    avoids_of_lt_src _ (lt_of_le_of_ne (Fin.zero_le _) hk.ne_zero.symm)
  rw [split, split, sub_sub_union hk hkk' hk', sub_union_sub hk hkk' hk', ← G_comp, ← G_comp,
    G_compat hn.ne' h0.ne hm hm', HSimplex.hcomp_assoc]
  · exact (G_tgt _ _ _ hk.ne_last).trans (G_src _ _ _ hk.ne_zero).symm
  · exact (G_tgt _ _ _ hk'.ne_zero).trans (G_src _ _ _ hk'.ne_zero).symm

lemma split_eq_split {c : (nerve (a ⟶ b)).obj m} {k k' : Fin (n + 3)} (hk : IsPinch c k)
    (hk' : IsPinch c k') : split h0 hn c k hk = split h0 hn c k' hk' := by
  rcases lt_trichotomy k k' with h | rfl | h
  · exact split_eq_split_of_lt h0 hn hk hk' h
  · rfl
  · exact (split_eq_split_of_lt h0 hn hk' hk h).symm

/-- The normal form can be computed by splitting at any pinch. -/
lemma N_split {c : (nerve (a ⟶ b)).obj m} {k : Fin (n + 3)} (hk : IsPinch c k) :
    N h0 hn c = split h0 hn c k hk := by
  by_cases h : ∃ j, ∃ hj : j ≠ i, Avoids c j
  · obtain ⟨j, hj, hc⟩ := h
    rw [N_of_avoids h0 hn hj hc, split_eq_G h0 hn hj hc hk]
  · have h' : ∃ k, IsPinch c k := ⟨k, hk⟩
    rw [N, dite_eq_right h, dite_eq_left h']
    exact split_eq_split h0 hn _ _

lemma N_id (a : Th.{v} (n + 2)) :
    N h0 hn ((eId SSet a).app m PUnit.unit) =
      ⟨vx i a, vx i a, idS (C := Thickening (Λ[n + 2, i] : SSet.{v})) _ m⟩ := by
  obtain ⟨j, hj, hja⟩ : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ a.as.down := by
    by_contra! h
    have h₀ := h ⟨0, by omega⟩
    have h₁ := h ⟨1, by omega⟩
    have h₂ := h ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h₀ h₁ h₂
    omega
  have hc : Avoids ((eId SSet a).app m PUnit.unit) j :=
    fun t ht ↦ hja (congr_arg ULift.down (Set.mem_singleton_iff.1 ht))
  rw [N_of_avoids h0 hn hj hc, G_id]
  exact HSimplex.mk_idS_congr (G_src j hj ((eId SSet a).app m PUnit.unit) (Ne.symm hja)) m

lemma N_src {c : (nerve (a ⟶ b)).obj m} (hc : c ∈ (hornHom n i a b).obj m) :
    (N h0 hn c).src = vx i a := by
  rcases hc with ⟨j, hj, hcj⟩ | ⟨k, hk⟩
  · rw [N_of_avoids h0 hn hj hcj]
    exact G_src _ _ _ (Avoids.src_ne hcj)
  · replace hk : IsPinch c k := hk
    rw [N_split h0 hn hk]
    exact (HSimplex.hcomp_src _ _).trans (G_src _ _ _ (lt_of_lt_of_le hk.1 (Fin.le_last _)).ne)

lemma N_tgt {c : (nerve (a ⟶ b)).obj m} (hc : c ∈ (hornHom n i a b).obj m) :
    (N h0 hn c).tgt = vx i b := by
  rcases hc with ⟨j, hj, hcj⟩ | ⟨k, hk⟩
  · rw [N_of_avoids h0 hn hj hcj]
    exact G_tgt _ _ _ (Avoids.tgt_ne hcj)
  · replace hk : IsPinch c k := hk
    rw [N_split h0 hn hk]
    exact (HSimplex.hcomp_tgt _ _ ((G_tgt _ _ _ (IsPinch.ne_last hk)).trans
      (G_src _ _ _ (IsPinch.ne_zero hk)).symm)).trans
        (G_tgt _ _ _ (lt_of_le_of_lt (Fin.zero_le _) hk.2.1).ne')

lemma N_union {a b e : Th.{v} (n + 2)} {c : (nerve (a ⟶ b)).obj m} {d : (nerve (b ⟶ e)).obj m}
    (hc : c ∈ (hornHom n i a b).obj m) (hd : d ∈ (hornHom n i b e).obj m) :
    N h0 hn (union c d) = (N h0 hn c).hcomp (N h0 hn d) := by
  by_cases hab : a.as.down = b.as.down
  · obtain rfl := th_ext hab
    rw [chain_eq_id c, id_union, N_id h0 hn, HSimplex.id_hcomp _ (N_src h0 hn hd)]
  by_cases hbe : b.as.down = e.as.down
  · obtain rfl := th_ext hbe
    rw [chain_eq_id d, union_id, N_id h0 hn, HSimplex.hcomp_id _ (N_tgt h0 hn hc)]
  have hab' : a.as.down < b.as.down :=
    lt_of_le_of_ne ((c.obj 0).left_le _ (c.obj 0).right : a.as.down ≤ b.as.down) hab
  have hbe' : b.as.down < e.as.down :=
    lt_of_le_of_ne ((d.obj 0).left_le _ (d.obj 0).right : b.as.down ≤ e.as.down) hbe
  have hk : IsPinch (union c d) b.as.down := ⟨hab', hbe', fun t ↦ Or.inr (d.obj t).left⟩
  have h₁ : sub a (pt n b.as.down) hk.1.le (union c d) = c :=
    chain_ext fun t ↦ subI_union_left _ _ (c.obj t).left (c.obj t).right
      (fun w hw ↦ ⟨(c.obj t).left_le w hw, (c.obj t).le_right w hw⟩)
        fun w hw ↦ (d.obj t).left_le w hw
  have h₂ : sub (pt n b.as.down) e hk.2.1.le (union c d) = d :=
    chain_ext fun t ↦ subI_union_right _ _ (d.obj t).left (d.obj t).right
      (fun w hw ↦ (c.obj t).le_right w hw)
        fun w hw ↦ ⟨(d.obj t).left_le w hw, (d.obj t).le_right w hw⟩
  rw [N_split h0 hn hk, split, h₁, h₂,
    N_of_avoids h0 hn hn.ne' (avoids_of_tgt_lt c (lt_of_lt_of_le hbe' (Fin.le_last _))),
    N_of_avoids h0 hn h0.ne (avoids_of_lt_src d (lt_of_le_of_lt (Fin.zero_le _) hab'))]

lemma N_map {c : (nerve (a ⟶ b)).obj m} (hc : c ∈ (hornHom n i a b).obj m) (f : m ⟶ m') :
    N h0 hn ((nerve (a ⟶ b)).map f c) = (N h0 hn c).map f := by
  rcases hc with ⟨j, hj, hcj⟩ | ⟨k, hk⟩
  · rw [N_of_avoids h0 hn hj (c := (nerve (a ⟶ b)).map f c) (fun t ↦ hcj _),
      N_of_avoids h0 hn hj hcj, G_map]
  · replace hk : IsPinch c k := hk
    rw [N_split h0 hn (hk.map f), N_split h0 hn hk, split, split, HSimplex.hcomp_map, G_map, G_map,
      sub_map, sub_map]

lemma Jh_N {c : (nerve (a ⟶ b)).obj m} (hc : c ∈ (hornHom n i a b).obj m) :
    Jh (N h0 hn c) = ⟨a, b, c⟩ := by
  rcases hc with ⟨j, hj, hcj⟩ | ⟨k, hk⟩
  · rw [N_of_avoids h0 hn hj hcj]
    exact Jh_G _ _ c hcj
  · replace hk : IsPinch c k := hk
    rw [N_split h0 hn hk, split, Jh_hcomp _ _ ((G_tgt _ _ _ hk.ne_last).trans
        (G_src _ _ _ hk.ne_zero).symm),
      Jh_G _ _ _ (avoids_of_tgt_lt _ (lt_of_le_of_ne (Fin.le_last _) hk.ne_last)),
      Jh_G _ _ _ (avoids_of_lt_src _ (lt_of_le_of_ne (Fin.zero_le _) hk.ne_zero.symm)),
      HSimplex.hcomp_mk]
    exact congr_arg (HSimplex.mk a b) (union_sub_sub hk)

/-- The normal form of the image of a generator is the generator. -/
lemma N_J_ι {x y : (Λ[n + 2, i] : SSet.{v}) _⦋0⦌} (g : Gen _ m x y) :
    N h0 hn (((J n i).map x y).app m (ι g)) = ⟨x, y, ι g⟩ := by
  obtain ⟨j, hj, hτ⟩ := (mem_horn_iff_notMem_range _ _).1 g.σ.2
  have hτ' : ∀ t, (stdSimplex.objEquiv g.σ.1).toOrderHom t ≠ j := fun t e ↦ hτ ⟨t, e⟩
  change N h0 hn (Jh (⟨x, y, ι g⟩ : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m)).s = _
  rw [Jh_ι]
  change N h0 hn ((thickMap (stdSimplex.objEquiv g.σ.1 : _ ⟶ ⦋n + 2⦌) _ _).app m g.c) = _
  rw [N_of_avoids h0 hn hj (avoids_thickMap _ hτ' _), G_thickMap j hj _ hτ']
  exact (mk_ι g).symm

variable {x y z : (Λ[n + 2, i] : SSet.{v}) _⦋0⦌}

omit h0 hn in
lemma J_map_id (x : (Λ[n + 2, i] : SSet.{v}) _⦋0⦌) :
    ((J n i).map x x).app m (𝟙 (P.mk x : P _ m)) = (eId SSet ((J n i).obj x)).app m PUnit.unit :=
  congr_arg (fun f ↦ f.app m PUnit.unit) ((J n i).map_id x)

omit h0 hn in
lemma J_map_comp (p : (P.mk x : P _ m) ⟶ P.mk y) (q : (P.mk y : P _ m) ⟶ P.mk z) :
    ((J n i).map x z).app m (p ≫ q) =
      union (((J n i).map x y).app m p) (((J n i).map y z).app m q) :=
  congr_arg (fun f ↦ f.app m (p, q)) ((J n i).map_comp x y z)

omit h0 hn in
lemma J_ι_mem (g : Gen _ m y z) :
    ((J n i).map y z).app m (ι g) ∈ (hornHom n i ((J n i).obj y) ((J n i).obj z)).obj m := by
  obtain ⟨j, hj, hτ⟩ := (mem_horn_iff_notMem_range _ _).1 g.σ.2
  have hτ' : ∀ t, (stdSimplex.objEquiv g.σ.1).toOrderHom t ≠ j := fun t e ↦ hτ ⟨t, e⟩
  change (fun s : HSimplex (Th.{v} (n + 2)) m ↦ s.s ∈ (hornHom n i s.src s.tgt).obj m)
    (Jh (⟨y, z, ι g⟩ : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m))
  rw [Jh_ι]
  exact Or.inl ⟨j, hj, avoids_thickMap _ hτ' _⟩

omit h0 hn in
/-- `Path[Λ] ⥤ Path[n + 2]` lands in `hornHom`. -/
lemma J_mem (p : (P.mk x : P _ m) ⟶ P.mk y) :
    ((J n i).map x y).app m p ∈ (hornHom n i ((J n i).obj x) ((J n i).obj y)).obj m := by
  induction p using P.induction with
  | id x =>
    rw [J_map_id]
    exact id_mem_hornHom _ _
  | comp p g h =>
    rw [J_map_comp]
    exact union_mem_hornHom h (J_ι_mem g)

/-- The normal form of the image of a morphism of `Path[Λ]` is that morphism: `N ∘ J = id`. -/
lemma N_J (p : (P.mk x : P _ m) ⟶ P.mk y) :
    N h0 hn (((J n i).map x y).app m p) =
      (⟨x, y, p⟩ : HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m) := by
  induction p using P.induction with
  | id x =>
    rw [J_map_id, N_id]
    exact HSimplex.mk_idS_congr (C := Thickening (Λ[n + 2, i] : SSet.{v})) (vx_J x) m
  | comp p g h =>
    rw [J_map_comp, N_union h0 hn (J_mem p) (J_ι_mem g), h, N_J_ι]
    exact HSimplex.hcomp_mk (C := Thickening (Λ[n + 2, i] : SSet.{v})) p (ι g)

variable (n i) in
/-- The simplicial functor `Path[Λ[n + 2, i]] ⥤ HornPath n i` induced by `J`. -/
noncomputable def hornFun :
    EnrichedFunctor SSet.{v} (Thickening (Λ[n + 2, i] : SSet.{v})) (HornPath.{v} n i) where
  obj x := hp n i ((J n i).obj x)
  map x y := Subcomplex.lift (B := hornHom n i ((J n i).obj x) ((J n i).obj y)) ((J n i).map x y)
    (by
      rintro m _ ⟨p, rfl⟩
      exact J_mem p)
  map_id x := by
    ext m ⟨⟩
    exact Subtype.ext (J_map_id x)
  map_comp x y z := by
    ext m ⟨p, q⟩
    exact Subtype.ext (J_map_comp p q)

/-- The maps on hom-objects of the inverse functor: the normal form. -/
noncomputable def invMap (a b : Th.{v} (n + 2)) :
    (hornHom n i a b : SSet.{v}) ⟶
      sHom (C := Thickening (Λ[n + 2, i] : SSet.{v})) (vx i a) (vx i b) :=
  mkHom (fun _ c ↦ N h0 hn c.1) (fun _ c ↦ N_src h0 hn c.2) (fun _ c ↦ N_tgt h0 hn c.2)
    (fun _ _ f c ↦ N_map h0 hn c.2 f)

lemma invMap_app {a b : Th.{v} (n + 2)} (c : (hornHom n i a b : SSet.{v}).obj m) :
    (⟨vx i a, vx i b, (invMap h0 hn a b).app m c⟩ :
      HSimplex (Thickening (Λ[n + 2, i] : SSet.{v})) m) = N h0 hn c.1 :=
  mk_mkHom_app _ _ _ _ c

/-- The inverse simplicial functor `HornPath n i ⥤ Path[Λ[n + 2, i]]`, given by the normal
form. -/
noncomputable def hornInv :
    EnrichedFunctor SSet.{v} (HornPath.{v} n i) (Thickening (Λ[n + 2, i] : SSet.{v})) where
  obj a := vx i (ForgetEnrichment.to SSet a).as
  map a b := invMap h0 hn (ForgetEnrichment.to SSet a).as (ForgetEnrichment.to SSet b).as
  map_id a := by
    ext m ⟨⟩
    exact HSimplex.mk_injective ((invMap_app h0 hn _).trans (N_id h0 hn _))
  map_comp a b c := by
    ext m ⟨x, y⟩
    exact HSimplex.mk_injective ((invMap_app h0 hn _).trans ((N_union h0 hn x.2 y.2).trans
      ((congr_arg₂ HSimplex.hcomp (invMap_app h0 hn x).symm (invMap_app h0 hn y).symm).trans
        (HSimplex.hcomp_mk _ _))))

lemma hornFun_comp_hornInv :
    (hornFun n i).comp SSet (hornInv h0 hn) = EnrichedFunctor.id SSet _ :=
  enrichedFunctor_ext fun _ _ _ p ↦ (invMap_app h0 hn _).trans (N_J h0 hn p)

lemma hornInv_comp_hornFun :
    (hornInv h0 hn).comp SSet (hornFun n i) = EnrichedFunctor.id SSet _ :=
  enrichedFunctor_ext fun _ _ _ c ↦ congr_arg (HSimplex.mk _ _) (Subtype.ext
    (HSimplex.mk_injective ((congr_arg Jh (invMap_app h0 hn c)).trans (Jh_N h0 hn c.2))))

end NormalForm

/-- **The path category of a horn** (Kerodon Proposition 2.4.5.8), for an inner horn: the
inclusion `Λ[n + 2, i] ↪ Δ[n + 2]` induces, on path categories, the inclusion `hornIncl` of
`HornPath n i` into `Path[n + 2]`. That is, `Path[Λⁿ⁺²ᵢ] → Path[n + 2]` is bijective on
objects, an isomorphism on every `Hom(j, k)` with `(j, k) ≠ (0, n + 2)`, and on `Hom(0, n + 2)`
it is the inclusion of the hollow cube (`mem_hornHom_iff`). Here `Path[Δⁿ⁺²] ⥤ Path[n + 2]` is
`SSet.Thickening.toTh` (an isomorphism by Kerodon Example 2.4.4.6, which we do not need).

Instead of Kerodon's freeness theorem (Theorem 2.4.4.10), the inverse `hornInv` is given by a
normal form: a chain of paths in `hornHom` is a single generator on the face opposite a vertex
`j ≠ i` that it avoids, or the composite of two such generators split at an interior vertex. -/
@[kerodon 00LR]
theorem thickening_horn (h0 : 0 < i) (hn : i < Fin.last (n + 2)) :
    ∃ e : SimplicialIso.{v} (SSet.Thickening (Λ[n + 2, i] : SSet.{v})) (HornPath.{v} n i),
      (SSet.Thickening.map Λ[n + 2, i].ι).comp SSet (SSet.Thickening.toTh (n + 2)) =
        e.hom.comp SSet (hornIncl n i) :=
  ⟨⟨hornFun n i, hornInv h0 hn, hornFun_comp_hornInv h0 hn, hornInv_comp_hornFun h0 hn⟩,
    enrichedFunctor_ext fun _ _ _ _ ↦ rfl⟩

end CategoryTheory.CordierPorter
