import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve.Adjunction
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialSet.Horn

universe v

open CategoryTheory Simplicial SimplicialCategory SimplicialNerve Opposite

namespace SSet.Thickening

variable (n : ℕ)

/-- The `n`-simplex of `N^hc(Path[n])` given by the identity, as a map `Δⁿ → N^hc(Path[n])`. -/
noncomputable abbrev toThNerve :
    uliftFunctor.{v, v}.obj (Δ[n] : SSet.{v}) ⟶ SimplicialNerve (Th.{v} n) :=
  (stdSimplexULiftIso.{v, v} ⦋n⦌).hom ≫
    (yonedaEquiv (X := SimplicialNerve (Th.{v} n)) (n := ⦋n⦌)).symm
      (EnrichedFunctor.id SSet (Th.{v} n))

/-- The simplicial functor `Path[Δⁿ] ⥤ Path[n]` corresponding to the identity `Path[n] ⥤ Path[n]`,
an `n`-simplex of `N^hc(Path[n])`. -/
noncomputable def toTh : EnrichedFunctor SSet.{v} (Thickening (Δ[n] : SSet.{v})) (Th.{v} n) :=
  lift (toThNerve n)

/-- `toTh` sends the generator `ι ⟨σ, c⟩` of `Path[Δⁿ]` to the image of the chain `c` under
`σ : [k] → [n]`. -/
lemma hval_toTh_ι {m : SimplexCategoryᵒᵖ} {x y : (Δ[n] : SSet.{v}) _⦋0⦌}
    (g : Gen (Δ[n] : SSet.{v}) m x y) :
    hval (toTh n) (ι g) = val (restr (stdSimplex.objEquiv g.σ) (EnrichedFunctor.id SSet _)) g.c :=
  (congr_arg (HSimplex.mk _ _) (liftHom_ι (toThNerve n) g)).trans (mk_genVal (toThNerve n) g)

end SSet.Thickening
