import MLWAS.FreePaths
namespace MLWAS.Continuous.Probe
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H F : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S : Finset V} {D : Trip G} {T : Finset (Trip G)}
  {q : ℕ}
variable {p : Move V} {J : Groups V}

def pending (H : Edges V) (T : Finset (Trip G)) (p : Move V) := T.filter fun D => ¬wins H p D
def taken (H : Edges V) (T : Finset (Trip G)) (p : Move V) := T.filter (wins H p)
theorem counts (H : Edges V) (T : Finset (Trip G)) (p : Move V) :
    (pending H T p).card + (taken H T p).card = T.card := by
  rw [add_comm]; exact card_filter_add_card_filter_not ..

theorem ratio (sub : H ⊆ G.E) (ok : K ⊆ G.E) (r : Routes G S K H J)
    (m : T ⊆ owed G S H) (best : Top H T p) :
    (T.card:ℝ)*(add G H p).card ≤ (taken H T p).card * (4*(levels G * load K H J:ℕ):ℝ) := by
  have u := density_bound sub ok r m best
  have sc : merit H T p * (p.2.card:ℝ) ≤ gain H T p := by
    by_cases h : p.2.card = 0
    · rw [h,Nat.cast_zero,mul_zero]
      exact sum_nonneg fun _ _ => value_pos _ _ _
    exact le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast h : (p.2.card:ℝ) ≠ 0))
  calc
    _ ≤ merit H T p * (levels G * load K H J:ℕ) * ↑(4*p.2.card*scale p.1.2) :=
      mul_le_mul u (Nat.cast_le.mpr (cost_bound G H p).2) (by positivity)
        (mul_nonneg (merit_pos ..) (by positivity))
    _ = merit H T p * (p.2.card:ℝ) * scale p.1.2 * (4*(levels G * load K H J:ℕ):ℝ) := by
      push_cast; ring
    _ ≤ gain H T p * scale p.1.2 * (4*(levels G * load K H J:ℕ):ℝ) := by gcongr
    _ = _ := by
      rw [gain_eq,div_mul_cancel₀ _ (show (scale p.1.2:ℝ) ≠ 0 by unfold scale; positivity)]
      rfl

theorem choose_next (sub : H ⊆ G.E) (m : T ⊆ owed G S H) (ne : T.Nonempty) :
    ∃ p, Top H T p ∧ (pending H T p).card < T.card := by
  obtain ⟨D,hd⟩ := ne
  have r := all_routes (input_ok G S) H
  obtain ⟨W,s,j,l,u,_⟩ := many sub Subset.rfl r (m hd)
  obtain ⟨e,he⟩ := card_pos.mp ((show 0 < scale j by unfold scale; positivity).trans_le u)
  obtain ⟨p,h,b⟩ := exists_max_image (moves G) (merit H T)
    ⟨((e,j),S),mem_product.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp (s he)).1,mem_range.mpr l⟩,mem_univ _⟩⟩
  have best : Top H T p := ⟨h,b⟩
  have a := density_bound sub Subset.rfl r m best
  have k : 0 < T.card := card_pos.mpr ⟨D,hd⟩
  have q : (taken H T p).card ≠ 0 := by
    intro e
    unfold taken at e
    rw [merit,gain_eq,e,Nat.cast_zero,zero_div,zero_div,zero_mul] at a
    exact (Nat.cast_pos.mpr k : (0:ℝ)<T.card).not_ge a
  have := counts H T p
  exact ⟨p,best,by omega⟩

inductive Run (G : Graph V) (H : Edges V) : Finset (Trip G) → Edges V → Prop
  | empty : Run G H ∅ ∅
  | buy {T : Finset (Trip G)} {p : Move V} {F : Edges V} :
    Top H T p → (pending H T p).card < T.card →
    Run G H (pending H T p) F → Run G H T (add G H p ∪ F)

theorem exists_run (sub : H ⊆ G.E) (m : T ⊆ owed G S H) : ∃ F, Run G H T F := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T; exact ⟨_,.empty⟩
    obtain ⟨p,b,r⟩ := choose_next sub m ne
    have s : pending H T p ⊆ T := filter_subset ..
    obtain ⟨F,h⟩ := ih _ ⟨s,fun u => r.not_ge (card_le_card u)⟩ (s.trans m)
    exact ⟨_,.buy b r h⟩

theorem achieved (h : Run G H T F) :
    F ⊆ G.E ∧ ∀ D ∈ T, Within G (H ∪ F) D.x D.y (limit D) := by
  induction h with
  | empty => simp
  | @buy T p F _ _ _ ih =>
    refine ⟨union_subset (cost_bound G H p).1 ih.1,?_⟩
    intro D h
    by_cases a : wins H p D
    · obtain ⟨_,l,w⟩ := included a
      exact ⟨_,l,w.mono (union_subset_union_right subset_union_left)⟩
    obtain ⟨_,l,w⟩ := ih.2 D (mem_filter.mpr ⟨h,a⟩)
    exact ⟨_,l,w.mono (union_subset_union_right subset_union_right)⟩

theorem paid (sub : H ⊆ G.E) (ok : K ⊆ G.E) (r : Routes G S K H J)
    (m : T ⊆ owed G S H) (h : Run G H T F) :
    (F.card:ℝ) ≤ (4*(levels G * load K H J:ℕ):ℝ)*harm T.card := by
  induction h with
  | empty => simp [harm]
  | @buy T p F best dec _ ih =>
    have u := ih ((filter_subset ..).trans m)
    have q := ratio sub ok r m best
    have a := harm_step (pending H T p).card (taken H T p).card
    rw [counts] at a
    have eq : ((add G H p).card:ℝ) ≤ (4*(levels G * load K H J:ℕ):ℝ)*
        (harm T.card-harm (pending H T p).card) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt dec) : (0:ℝ) < T.card)
      exact q.trans ((mul_le_mul_of_nonneg_right a (by positivity)).trans_eq (by ring))
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le ..)).trans
    rw [Nat.cast_add]
    linarith only [u,eq]

end
end MLWAS.Continuous.Probe

