import LocalError.Triangle

/-! A strict implication for individual subgraphs, as discussed at v2 L223–225. -/
noncomputable section
namespace LocalError.Examples
open SimpleGraph Finset Network Clique

abbrev B := Fin 4
def length4 (e : Sym2 B) : ℕ :=
  if e = s(0,2) then 1 else if e = s(1,2) ∨ e = s(2,3) then 8 else
    if e = s(1,3) then 22 else 11

def four : Network B where
  G := ⊤
  w := fun e => length4 e
  pos := by
    intro e
    have hl : 0 < length4 e := by unfold length4;split_ifs <;> decide
    exact_mod_cast hl

def spoke (i : B) : ℕ := if i = 0 then 0 else length4 s(0,i)

theorem spoke_route (i : B) : four.Route (Clique.star (0:B)) 0 i (spoke i) := by
  by_cases hi : i = 0
  · subst i;simpa [spoke] using (Network.refl (N := four) (H := Clique.star (0:B)) 0)
  have h : s(0,i) ∈ Clique.star (0:B) := mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have a : four.G.Adj 0 i := (top_adj _ _).mpr (Ne.symm hi)
  exact (step a h).weaken (by simp [spoke,hi,four])

theorem simulated {x y : B} (p : four.G.Walk x y) :
    four.Route (Clique.star (0:B)) x y ((3/2)*four.cost p) := by
  induction p with
  | nil => simpa using (Network.refl (N := four) (H := Clique.star (0:B)) _)
  | @cons i j k a p ih =>
    have aux : ∀ i j : B, i ≠ j → 2*(spoke i+spoke j) ≤ 3*length4 s(i,j) := by decide
    have le : (2:ℝ)*((spoke i:ℝ)+spoke j) ≤ 3*four.w s(i,j) := by
      change _ ≤ 3*(length4 s(i,j) : ℝ)
      exact_mod_cast aux i j a.ne
    apply (((spoke_route i).symm.trans (spoke_route j)).trans ih).weaken
    rw [cost_cons]
    linarith

def through : four.G.Walk 1 3 :=
  .cons (show four.G.Adj 1 2 from (top_adj _ _).mpr (by decide))
    (.cons (show four.G.Adj 2 3 from (top_adj _ _).mpr (by decide)) .nil)

def level (k : ℕ) (i : B) : ℕ := if i = 1 then 0 else if i = 3 then 2*k else k

theorem strictStretch :
    four.Valid (Clique.star (0:B)) ∧
    (∀ x y (p : four.G.Walk x y), four.Route (Clique.star (0:B)) x y ((3/2)*four.cost p)) ∧
    four.Short through ∧ four.cost through = 16 ∧ four.peak through = 8 ∧
    ¬ four.Spans univ (Clique.star (0:B)) (1/2) := by
  have hw : four.w s(1,2) = 8 := by change ((8:ℕ) : ℝ) = 8;norm_num
  have hw' : four.w s(2,3) = 8 := by change ((8:ℕ) : ℝ) = 8;norm_num
  have hc : four.cost through = 16 := by unfold through;rw [cost_cons,cost_cons,hw,hw',cost_nil];norm_num
  have hp : four.peak through = 8 := by norm_num [peak,through,hw,hw']
  have hs : four.Short through := by
    intro q
    have hl : ∀ i j : B, level 8 j ≤ level 8 i + length4 s(i,j) := by decide
    have ho := potential (N := four) (fun i => level 8 i) q (by
      intro i j _
      change _ ≤ _ + (length4 s(i,j) : ℝ)
      exact_mod_cast hl i j)
    rw [hc]
    norm_num [level] at ho
    exact ho
  refine ⟨(star_ok (0:B)).1,fun _ _ => simulated,hs,hc,hp,?_⟩
  intro h
  obtain ⟨q,hq,he⟩ := h.2 (1,3) (mem_univ _) through hs
  have hl : ∀ i j : B, s(i,j) ∈ Clique.star (0:B) → level 11 j ≤ level 11 i + length4 s(i,j) := by decide
  change four.G.Walk 1 3 at q
  have ho := potential (N := four) (fun i => level 11 i) q (by
    intro i j hij
    change _ ≤ _ + (length4 s(i,j) : ℝ)
    exact_mod_cast hl i j (hq _ hij))
  norm_num [level] at ho
  rw [hc,hp] at he
  linarith

end LocalError.Examples
