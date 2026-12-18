import Mathlib.AlgebraicTopology.SimplexCategory.Basic

open CategoryTheory Simplicial

namespace SimplexCategory

variable {n : ℕ}

/-- A retraction of the coface `δ j`. -/
lemma exists_retraction_δ (j : Fin (n + 2)) : ∃ s : ⦋n + 1⦌ ⟶ ⦋n⦌, δ j ≫ s = 𝟙 _ := by
  by_cases hj : j = Fin.last _
  · exact ⟨σ (Fin.last _), δ_comp_σ_succ' (by simp [hj])⟩
  · exact ⟨σ (j.castPred hj), δ_comp_σ_self' (by simp)⟩

/-- There is an endomorphism of `[n + 2]` which avoids `j` and `k` and fixes the other vertices:
a retraction onto the face missing `j` and `k`. -/
lemma exists_collapse (j k : Fin (n + 3)) :
    ∃ g : ⦋n + 2⦌ ⟶ ⦋n + 2⦌, (∀ t, g.toOrderHom t ≠ j ∧ g.toOrderHom t ≠ k) ∧
      ∀ t, t ≠ j → t ≠ k → g.toOrderHom t = t := by
  obtain ⟨s, hs⟩ := exists_retraction_δ k
  have hs' (t) : s.toOrderHom (k.succAbove t) = t := congr_arg (fun f ↦ f.toOrderHom t) hs
  by_cases hjk : j = k
  · subst hjk
    refine ⟨s ≫ δ j, fun t ↦ ⟨Fin.succAbove_ne j _, Fin.succAbove_ne j _⟩, fun t ht _ ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq ht
    exact congr_arg j.succAbove (hs' t)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjk
    obtain ⟨r, hr⟩ := exists_retraction_δ j
    refine ⟨s ≫ r ≫ δ j ≫ δ k, fun t ↦ ⟨fun h ↦ ?_, Fin.succAbove_ne k _⟩, fun t htj htk ↦ ?_⟩
    · exact Fin.succAbove_ne j _ (Fin.succAbove_right_injective h)
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq htk
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ htj (h ▸ rfl) : t ≠ j)
      change k.succAbove (j.succAbove (r.toOrderHom (s.toOrderHom _))) = _
      rw [hs', show r.toOrderHom (j.succAbove t) = t from congr_arg (fun f ↦ f.toOrderHom t) hr]

/-- An endomorphism of `[n + 2]` which avoids `j` and `k` and fixes the other vertices. -/
noncomputable def collapse (j k : Fin (n + 3)) : ⦋n + 2⦌ ⟶ ⦋n + 2⦌ :=
  (exists_collapse j k).choose

lemma collapse_ne (j k t : Fin (n + 3)) :
    (collapse j k).toOrderHom t ≠ j ∧ (collapse j k).toOrderHom t ≠ k :=
  (exists_collapse j k).choose_spec.1 t

lemma collapse_apply {j k t : Fin (n + 3)} (hj : t ≠ j) (hk : t ≠ k) :
    (collapse j k).toOrderHom t = t :=
  (exists_collapse j k).choose_spec.2 t hj hk

lemma comp_collapse {p : ℕ} (d : ⦋p⦌ ⟶ ⦋n + 2⦌) {j k : Fin (n + 3)}
    (hd : ∀ t, d.toOrderHom t ≠ j ∧ d.toOrderHom t ≠ k) : d ≫ collapse j k = d := by
  ext t : 3
  exact collapse_apply (hd t).1 (hd t).2

end SimplexCategory

namespace SimplexCategory

variable {m n p : ℕ}

/-- The map `[m + 1] → [n + 1]` which fixes `0` and is `f` on `{1, …, m + 1}`: the join
`id_{[0]} ⋆ f : [0] ⋆ [m] → [0] ⋆ [n]`. -/
def consMap (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  mkHom ⟨Fin.cases 0 fun i ↦ (f.toOrderHom i).succ, by
    intro a b h
    cases a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      cases b using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos a))
      | succ b => exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))⟩

@[simp]
lemma consMap_zero (f : ⦋m⦌ ⟶ ⦋n⦌) : (consMap f).toOrderHom 0 = 0 := rfl

@[simp]
lemma consMap_succ (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (consMap f).toOrderHom i.succ = (f.toOrderHom i).succ := rfl

@[simp]
lemma consMap_id : consMap (𝟙 ⦋m⦌) = 𝟙 _ := by
  ext i : 3
  cases i using Fin.cases <;> rfl

lemma consMap_comp (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋p⦌) :
    consMap (f ≫ g) = consMap f ≫ consMap g := by
  ext i : 3
  cases i using Fin.cases <;> rfl

lemma const_comp_consMap (f : ⦋m⦌ ⟶ ⦋n⦌) :
    const ⦋0⦌ ⦋m + 1⦌ 0 ≫ consMap f = const ⦋0⦌ ⦋n + 1⦌ 0 := by
  ext i : 3
  rfl

lemma δ_zero_comp_consMap (f : ⦋m⦌ ⟶ ⦋n⦌) : δ 0 ≫ consMap f = f ≫ δ 0 := by
  ext i : 3
  rfl

/-- The map `[m + 1] → [n + 1]` which fixes the last vertex and is `f` on `{0, …, m}`: the join
`f ⋆ id_{[0]} : [m] ⋆ [0] → [n] ⋆ [0]`. -/
def snocMap (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  mkHom ⟨Fin.lastCases (Fin.last _) fun i ↦ (f.toOrderHom i).castSucc, by
    intro a b h
    cases b using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact Fin.le_last _
    | cast b =>
      cases a using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simp only [Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff]
        exact f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h)⟩

@[simp]
lemma snocMap_last (f : ⦋m⦌ ⟶ ⦋n⦌) : (snocMap f).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (n + 2))

@[simp]
lemma snocMap_castSucc (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (snocMap f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (n + 2)) _

@[simp]
lemma snocMap_id : snocMap (𝟙 ⦋m⦌) = 𝟙 _ := by
  ext i : 3
  cases i using Fin.lastCases with
  | last => exact snocMap_last _
  | cast i => exact snocMap_castSucc _ i

lemma snocMap_comp (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋p⦌) :
    snocMap (f ≫ g) = snocMap f ≫ snocMap g := by
  ext i : 3
  cases i using Fin.lastCases with
  | last =>
    change _ = (snocMap g).toOrderHom ((snocMap f).toOrderHom _)
    rw [snocMap_last, snocMap_last, snocMap_last]
  | cast i =>
    change _ = (snocMap g).toOrderHom ((snocMap f).toOrderHom _)
    rw [snocMap_castSucc, snocMap_castSucc, snocMap_castSucc]
    rfl

lemma const_comp_snocMap (f : ⦋m⦌ ⟶ ⦋n⦌) :
    const ⦋0⦌ ⦋m + 1⦌ (Fin.last _) ≫ snocMap f = const ⦋0⦌ ⦋n + 1⦌ (Fin.last _) := by
  ext i : 3
  exact snocMap_last f

lemma δ_last_comp_snocMap (f : ⦋m⦌ ⟶ ⦋n⦌) :
    δ (Fin.last _) ≫ snocMap f = f ≫ δ (Fin.last _) := by
  ext i : 3
  change (snocMap f).toOrderHom (Fin.last _ |>.succAbove i) = (Fin.last _).succAbove _
  rw [Fin.succAbove_last, Fin.succAbove_last, snocMap_castSucc]

end SimplexCategory
