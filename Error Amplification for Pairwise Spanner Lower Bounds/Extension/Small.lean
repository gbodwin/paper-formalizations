import Extension.Pad
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section
variable {V : Type} [Fintype V] {N X k d : ℕ} {a b L : ℝ} {sub : Bool}

/-- The single instance needed at a selected input size. -/
def Input (a b L : ℝ) (n s : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)), S.card = s ∧
    ∀ M, Spans G M (S ×ˢ S) 0 → (n : ℝ)^a * (s : ℝ)^b ≤ L*M.edgeFinset.card

theorem exact_upper (G : SimpleGraph V) (S : Finset V) :
    ∃ M, Spans G M (S ×ˢ S) 0 ∧ M.edgeFinset.card ≤ S.card * Fintype.card V := by
  choose A ha hb hc using bfs G
  have hu : Uses G (S.biUnion A) := by
    intro e he
    obtain ⟨x,_,h⟩ := mem_biUnion.mp he
    exact ha x _ h
  obtain ⟨M,hm,hM,hc'⟩ := realize hu
  refine ⟨M,⟨hm,?_⟩,hc'.trans (card_biUnion_le_card_mul _ _ _ (fun x _ => hb x))⟩
  rintro ⟨x,y⟩ hp
  have h := (mem_product.mp hp).2
  simpa using hc y M (fun e he => hM _ (mem_biUnion.mpr ⟨y,h,he⟩)) x

open Amplification.Threshold in
lemma ends (hn : 2 ≤ N) (sub : Bool) (X : ℕ) (hx : feasible sub N X) (r : ℕ) :
    ∃ P, count sub P ≤ X ∧
      ∀ H, Spans (line N) H P r → N ≤ 2 * H.edgeFinset.card := by
  let x : Fin N := ⟨0,by omega⟩
  let y : Fin N := ⟨N-1,by omega⟩
  refine ⟨{(x,y)},?_,?_⟩
  · cases sub
    · simpa [count] using (show 1 ≤ X ∧ X ≤ N^2 from hx).1
    · have hl : (terminals {(x,y)}).card ≤ 2 := by
        simpa using (terminal_bounds ({(x,y)} : Finset (Fin N × Fin N))).1
      exact hl.trans (show 2 ≤ X ∧ X ≤ N from hx).1
  intro H h
  have reach : (line N).Reachable x y := line_reach _ _
  obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_edist
  have hh : H.edist x y ≤ (line N).edist x y + r := h.2 (x,y) (mem_singleton_self _)
  rw [← hp,← Nat.cast_add] at hh
  have hr := edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hh)
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  have bound : N-1 ≤ 0 + q.length := line_walk h.1 q
  have sub' : q.edges.toFinset ⊆ H.edgeFinset := fun _ he =>
    mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have size := card_le_card sub'
  rw [List.toFinset_card_of_nodup (q.isPath_of_length_eq_dist hq).isTrail.edges_nodup,
      Walk.length_edges] at size
  omega

def smallConst (b L g : ℝ) (d B : ℕ) :=
  (L * d / (d : ℝ)^b) * max 1 ((B : ℝ)^g) * 2

lemma few {B : ℕ} (g : ℝ) (r : ℕ) (hn : 2 ≤ N) (hd : 0 < d) (hL : 0 < L)
    (h : Input a b L N d) (hx : feasible sub N X) (hX : X ≤ B) :
    Target sub N X r ((N : ℝ)^a * (X : ℝ)^g) (smallConst b L g d B) := by
  obtain ⟨G,S,hS,lower⟩ := h
  obtain ⟨M,hm,hM⟩ := exact_upper G S
  rw [hS,Fintype.card_fin] at hM
  have up : (N : ℝ)^a ≤ L*d/(d : ℝ)^b * N := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < (d : ℝ)^b)).mpr
    rw [mul_assoc]
    exact (lower M hm).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hL.le)
  have pos : 1 ≤ X := by cases sub <;> simp [feasible] at hx <;> omega
  have hb : 0 < B := pos.trans hX
  have down : (X : ℝ)^g ≤ max 1 ((B : ℝ)^g) := by
    simpa using rpow_interval (x := 1) (X := X) (K := B) one_pos (by positivity)
      (by exact_mod_cast pos) (by simpa using (show (X : ℝ) ≤ B by exact_mod_cast hX)) g
  obtain ⟨P,hp,hard⟩ := ends hn sub X hx r
  apply pad (Threshold.line N) (by unfold smallConst; positivity) hx (by simp) hp
  intro H hH
  have he : (N : ℝ) ≤ 2*H.edgeFinset.card := by exact_mod_cast hard H hH
  apply (mul_le_mul up down (by positivity) (by positivity)).trans
  unfold smallConst
  rw [mul_right_comm _ (N : ℝ),mul_assoc _ 2]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end Extension
