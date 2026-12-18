import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve.PathCategory

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory SimplicialThickening
  SimplicialNerve Opposite

namespace SSet.Thickening

variable {S S' : SSet.{v}} {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- The map `Hom(Path[S], D) → Hom(S, N^hc(D))` of the adjunction `Path[-] ⊣ N^hc`
(Kerodon Corollary 2.4.4.4): precompose a simplicial functor `F : Path[S] ⥤ D` with the comparison
map `u : S → N^hc(Path[S])`, so an `n`-simplex `σ` goes to `Path[n] ⥤ Path[S] ⥤ D`.

`D` may have objects in any universe `u`, while `Path[S]` and the hom-objects of `D` live in `v`.
The simplicial set `N^hc(D)` lives in `max u v`, so the source is the universe lift of `S`. -/
def toNerve (F : EnrichedFunctor SSet.{v} (Thickening S) D) :
    uliftFunctor.{u, v}.obj S ⟶ SimplicialNerve D where
  app n := TypeCat.ofHom fun σ ↦ (unitSimplex (n := n.unop.len) σ.down).comp SSet F
  naturality n n' f := by
    ext σ
    change (unitSimplex (S.map f.unop.op σ.down)).comp SSet F =
      restr f.unop ((unitSimplex σ.down).comp SSet F)
    rw [unitSimplex_map]
    exact EnrichedFunctor.comp_assoc _ _ _

section Lift

variable (φ : uliftFunctor.{u, v}.obj S ⟶ SimplicialNerve D) {m m' : SimplexCategoryᵒᵖ}
  {x y z : S _⦋0⦌}

/-- The simplex of the simplicial nerve of `D` given by a simplex of `S`. -/
abbrev simplex {n : ℕ} (σ : S _⦋n⦌) : Simplex D n := φ.app _ ⟨σ⟩

lemma simplex_map {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (σ : S _⦋n⦌) :
    simplex φ (S.map θ.op σ) = restr θ (simplex φ σ) :=
  NatTrans.naturality_apply φ θ.op (⟨σ⟩ : ULift _)

/-- The value on objects of the simplicial functor `Path[S] ⥤ D` given by `φ`. -/
def liftObj (x : S _⦋0⦌) : D := (simplex φ x).obj ⟨⟨0⟩⟩

lemma simplex_obj {n : ℕ} (σ : S _⦋n⦌) (a : Th.{v} n) :
    (simplex φ σ).obj a = liftObj φ (vertex S σ a) := by
  rw [liftObj, vertex, simplex_map]
  rfl

/-- The value on a generating morphism of the simplicial functor `Path[S] ⥤ D` given by `φ`. -/
def genVal (g : Gen S m x y) : (sHom (liftObj φ x) (liftObj φ y)).obj m :=
  (val (simplex φ g.σ) g.c).get ((simplex_obj φ g.σ g.a).trans (congr_arg _ g.src))
    ((simplex_obj φ g.σ g.b).trans (congr_arg _ g.tgt))

lemma mk_genVal (g : Gen S m x y) :
    (⟨_, _, genVal φ g⟩ : HSimplex D m) = val (simplex φ g.σ) g.c :=
  HSimplex.mk_get _ _ _

/-- The values on generating morphisms, as a prefunctor. -/
def liftGen (m : SimplexCategoryᵒᵖ) : Vtx S m ⥤q Level D m where
  obj x := ⟨liftObj φ x.as⟩
  map g := genVal φ g

lemma lift_liftGen (g : Gen S m x y) : (Paths.lift (liftGen φ m)).map g.toPath = genVal φ g :=
  Paths.lift_toPath (liftGen φ m) (X := ⟨x⟩) (Y := ⟨y⟩) g

/-- The functor `P S m ⥤ Level D m` given by `φ`. -/
def liftFunctor (m : SimplexCategoryᵒᵖ) : P S m ⥤ Level D m :=
  CategoryTheory.Quotient.lift _ (Paths.lift (liftGen φ m)) (by
    rintro _ _ _ _ (⟨θ, σ, c, hx, hy, hx', hy'⟩ | ⟨σ, c, c', hx, hy, hz⟩ | ⟨σ, a, hx⟩)
    · rw [lift_liftGen, lift_liftGen]
      refine HSimplex.mk_injective ?_
      rw [mk_genVal, mk_genVal, simplex_map]
      rfl
    · rw [CategoryTheory.Functor.map_comp, lift_liftGen, lift_liftGen, lift_liftGen]
      exact HSimplex.mk_injective ((HSimplex.hcomp_mk _ _).symm.trans
        ((congr_arg₂ HSimplex.hcomp (mk_genVal φ ⟨σ, c, hx, hy⟩)
          (mk_genVal φ ⟨σ, c', hy, hz⟩)).trans
          ((val_union _ c c').symm.trans (mk_genVal φ ⟨σ, union c c', hx, hz⟩).symm)))
    · rw [CategoryTheory.Functor.map_id, lift_liftGen]
      exact HSimplex.mk_injective ((mk_genVal φ ⟨σ, idS a m, hx, hx⟩).trans
        ((congr_arg (HSimplex.mk _ _) (map_idS _ a m)).trans
          (HSimplex.mk_idS_congr ((simplex_obj φ σ a).trans (congr_arg _ hx)) m))))

/-- The value on a morphism of `P S m` of the simplicial functor `Path[S] ⥤ D` given by `φ`. -/
def liftHom (p : (P.mk x : P S m) ⟶ P.mk y) : (sHom (liftObj φ x) (liftObj φ y)).obj m :=
  (liftFunctor φ m).map p

lemma liftHom_id (x : S _⦋0⦌) (m : SimplexCategoryᵒᵖ) :
    liftHom φ (𝟙 (P.mk x : P S m)) = idS (liftObj φ x) m :=
  (liftFunctor φ m).map_id _

lemma liftHom_comp (p : (P.mk x : P S m) ⟶ P.mk y) (q : (P.mk y : P S m) ⟶ P.mk z) :
    liftHom φ (p ≫ q) = comp (liftHom φ p) (liftHom φ q) :=
  (liftFunctor φ m).map_comp p q

lemma liftHom_ι (g : Gen S m x y) : liftHom φ (ι g) = genVal φ g :=
  lift_liftGen φ g

lemma liftHom_mapHom (f : m ⟶ m') (p : (P.mk x : P S m) ⟶ P.mk y) :
    liftHom φ (P.mapHom f p) = (sHom _ _).map f (liftHom φ p) := by
  induction p using P.induction with
  | id x => rw [P.mapHom_id, liftHom_id, liftHom_id, idS_map]
  | comp p g h =>
    rw [P.mapHom_comp, liftHom_comp, h, P.mapHom_ι, liftHom_ι, liftHom_comp, liftHom_ι,
      SimplicialCategory.comp_map]
    congr 1
    refine HSimplex.mk_injective ?_
    rw [mk_genVal]
    exact (val_map _ f g.c).trans (congr_arg (HSimplex.map · f) (mk_genVal φ g).symm)

/-- The simplicial functor `Path[S] ⥤ D` corresponding to a map `φ : S ⟶ N^hc(D)`. -/
def lift : EnrichedFunctor SSet.{v} (Thickening S) D where
  obj x := liftObj φ x
  map x y :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦ liftHom φ p
      naturality := fun _ _ f ↦ by
        ext p
        exact liftHom_mapHom φ f p }
  map_id x := by
    ext m ⟨⟩
    exact liftHom_id φ x m
  map_comp x y z := by
    ext m ⟨p, q⟩
    exact liftHom_comp φ p q

/-- `lift φ` extends `φ` along the comparison map. -/
lemma toNerve_lift : toNerve (lift φ) = φ := by
  ext n σ
  change (unitSimplex (n := n.unop.len) σ.down).comp SSet (lift φ) = simplex φ σ.down
  refine eq_of_val fun a b m c ↦ ?_
  exact (congr_arg (HSimplex.mk _ _) (liftHom_ι φ _)).trans (mk_genVal φ ⟨σ.down, c, rfl, rfl⟩)

/-- A simplicial functor out of `Path[S]` is determined by its restriction along the comparison
map. -/
lemma lift_toNerve (F : EnrichedFunctor SSet.{v} (Thickening S) D) : lift (toNerve F) = F := by
  set φ := toNerve F
  have hobj (x : S _⦋0⦌) : liftObj φ x = F.obj x := congr_arg F.obj (vertex_zero x)
  have hgen {m : SimplexCategoryᵒᵖ} {x y : S _⦋0⦌} (g : Gen S m x y) :
      val (simplex φ g.σ) g.c = hval F (ι g) := by
    obtain ⟨σ, c, rfl, rfl⟩ := g
    rfl
  refine enrichedFunctor_ext fun x y m p ↦ ?_
  induction p using P.induction with
  | id x =>
    exact (congr_arg (HSimplex.mk _ _) (liftHom_id φ x m)).trans
      ((HSimplex.mk_idS_congr (hobj x) m).trans (hval_id F x m).symm)
  | comp p g h =>
    exact (hval_comp (lift φ) p (ι g)).trans ((congr_arg₂ HSimplex.hcomp h
      ((congr_arg (HSimplex.mk _ _) (liftHom_ι φ g)).trans ((mk_genVal φ g).trans (hgen g)))).trans
        (hval_comp F p (ι g)).symm)

end Lift

variable (S D) in
/-- **The adjunction `Path[-] ⊣ N^hc`** (Kerodon Corollary 2.4.4.4), as an explicit bijection of
Hom-sets: simplicial functors `Path[S] ⥤ D` are the same as maps `S ⟶ N^hc(D)`. The forward map is
`toNerve` (precomposition with the comparison map), the inverse is `lift`. Equivalently,
the comparison map exhibits `Path[S]` as a path category of `S` (Kerodon Definition 2.4.4.1).

We state the bijection rather than an `Adjunction` so that `D` can live in any universe. -/
@[kerodon 00L4]
def homEquiv : EnrichedFunctor SSet.{v} (Thickening S) D ≃
    (uliftFunctor.{u, v}.obj S ⟶ SimplicialNerve D) where
  toFun := toNerve
  invFun := lift
  left_inv := lift_toNerve
  right_inv := toNerve_lift

@[simp]
lemma homEquiv_apply (F : EnrichedFunctor SSet.{v} (Thickening S) D) : homEquiv S D F = toNerve F :=
  rfl

variable (f : S ⟶ S')

/-- Naturality of the bijection in `S`: restricting a simplicial functor along `Path[f]`
corresponds to precomposing with `f`. -/
lemma toNerve_map (F : EnrichedFunctor SSet.{v} (Thickening S') D) :
    toNerve ((map f).comp SSet F) = uliftFunctor.map f ≫ toNerve F := by
  ext n σ
  change (unitSimplex (n := n.unop.len) σ.down).comp SSet ((map f).comp SSet F) =
    (unitSimplex (f.app _ σ.down)).comp SSet F
  rw [← EnrichedFunctor.comp_assoc, unitSimplex_comp_map]

/-- **Lifting problems for `N^hc(D)` are extension problems for simplicial functors.** A map
`σ₀ : S ⟶ N^hc(D)` extends along `f : S ⟶ S'` if and only if the corresponding simplicial functor
`Path[S] ⥤ D` extends along `Path[f] : Path[S] ⥤ Path[S']`. This is how Kerodon turns the horn
filling problem for `N^hc(D)` into a problem about simplicial categories (proof of Theorem
2.4.5.1). -/
theorem exists_extension_iff (σ₀ : uliftFunctor.{u, v}.obj S ⟶ SimplicialNerve D) :
    (∃ σ : uliftFunctor.{u, v}.obj S' ⟶ SimplicialNerve D, uliftFunctor.map f ≫ σ = σ₀) ↔
      ∃ F : EnrichedFunctor SSet.{v} (Thickening S') D,
        (map f).comp SSet F = (homEquiv S D).symm σ₀ := by
  refine ⟨fun ⟨σ, h⟩ ↦ ⟨(homEquiv S' D).symm σ, (homEquiv S D).injective ?_⟩,
    fun ⟨F, h⟩ ↦ ⟨homEquiv S' D F, ?_⟩⟩
  · rw [Equiv.apply_symm_apply, homEquiv_apply, toNerve_map, ← homEquiv_apply,
      Equiv.apply_symm_apply, h]
  · rw [homEquiv_apply, ← toNerve_map, h, ← homEquiv_apply, Equiv.apply_symm_apply]

end SSet.Thickening
