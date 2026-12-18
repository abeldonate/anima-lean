import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialCategory.KanComplex
import AnimaLean.ForMathlib.AlgebraicTopology.SimplicialNerve.Quasicategory

universe u

open CategoryTheory

namespace SSet

/-- The anima is the simplicial nerve (homotopy coherent Nerve) of the simplicial category of
Kan complexes. -/
@[kerodon 00TZ]
def anima : SSet.{u + 1} := SimplicialNerve KanComplexCat.{u}

/-- The `∞`-category of anima is a quasicategory (Kerodon Proposition 3.1.6.2): by Cordier–Porter,
since the simplicial category of Kan complexes is locally Kan (`00TN`). -/
@[kerodon 01YY]
instance : Quasicategory anima.{u} :=
  inferInstanceAs (Quasicategory (SimplicialNerve KanComplexCat.{u}))

end SSet
