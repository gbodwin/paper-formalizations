import MLWAS.Charge
namespace MLWAS.Continuous.Cut
open Finset
noncomputable section
open scoped Classical
open Pack
open Repair (hubBits)
variable {V : Type} [Fintype V] {G : Continuous.Graph V} {K H : Edges V}
  {x y z : V} {e : Sym2 V} {d i : ℝ} {S Z : Finset V} {D : Trip G} {T : Finset (Trip G)}
variable {p : Move V}

def pending (T : Finset (Trip G)) (p : Move V) := T.filter fun D => ¬wins p D
def taken (T : Finset (Trip G)) (p : Move V) := T.filter (wins p)

theorem counts (T : Finset (Trip G)) (p : Move V) :
    (pending T p).card + (taken T p).card = T.card := by
  rw [add_comm]; exact card_filter_add_card_filter_not ..

theorem ratio (ok : Spans G K (2*G.W) S) (m : T ⊆ demand G S) (best : Best T p)
    (Z : Finset V) :
    (T.card:ℝ)*(edges G p).card ≤ (taken T p).card * (charge G S K Z:ℝ) := by
  have u := density_bound ok m best Z
  have score_le : score T p * (base p:ℝ) ≤ gain T p := by
    by_cases h : base p = 0
    · rw [h,Nat.cast_zero,mul_zero]
      exact sum_nonneg fun _ _ => value_pos _ _
    exact le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast h : (base p:ℝ) ≠ 0))
  calc
    _ ≤ score T p * (charge G S K Z:ℝ) * ↑(base p * step p) :=
      mul_le_mul u (Nat.cast_le.mpr (cost_bound G p).2) (by positivity)
        (mul_nonneg (score_pos ..) (by positivity))
    _ = score T p * (base p:ℝ) * (step p:ℝ) * (charge G S K Z:ℝ) := by
      rw [Nat.cast_mul]; ring
    _ ≤ gain T p * (step p:ℝ) * (charge G S K Z:ℝ) := by gcongr
    _ = _ := by
      rw [gain_eq,div_mul_cancel₀ _ (Nat.cast_pos.mpr (step_pos p) : (0:ℝ) < step p).ne']
      rfl

theorem choose_next (m : T ⊆ demand G S) (ne : T.Nonempty) :
    ∃ p, Best T p ∧ (pending T p).card < T.card := by
  obtain ⟨D,hd⟩ := ne
  obtain ⟨p,h,b⟩ := exists_max_image (moves G) (score T)
    ⟨.inl D.x,mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)⟩
  have best : Best T p := ⟨h,b⟩
  have u := density_bound (input_ok G S) m best ∅
  have k : 0 < T.card := card_pos.mpr ⟨D,hd⟩
  have q : (taken T p).card ≠ 0 := by
    intro e
    unfold taken at e
    rw [score,gain_eq,e,Nat.cast_zero,zero_div,zero_div,zero_mul] at u
    exact (Nat.cast_pos.mpr k : (0:ℝ)<T.card).not_ge u
  have := counts T p
  exact ⟨p,best,by omega⟩

inductive Run (G : Graph V) : Finset (Trip G) → Edges V → Prop
  | empty : Run G ∅ ∅
  | buy {T : Finset (Trip G)} {p : Move V} {H : Edges V} :
    Best T p → (pending T p).card < T.card →
    Run G (pending T p) H → Run G T (edges G p ∪ H)

theorem exists_run (m : T ⊆ demand G S) : ∃ H, Run G T H := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T; exact ⟨_,.empty⟩
    obtain ⟨p,b,r⟩ := choose_next m ne
    have s : pending T p ⊆ T := filter_subset ..
    obtain ⟨H,h⟩ := ih _ ⟨s,fun u => r.not_ge (card_le_card u)⟩ (s.trans m)
    exact ⟨_,.buy b r h⟩

theorem achieved (h : Run G T H) :
    H ⊆ G.E ∧ ∀ D ∈ T, Within G H D.x D.y (limit D) := by
  induction h with
  | empty => simp
  | @buy T p H _ _ _ ih =>
    refine ⟨union_subset (cost_bound G p).1 ih.1,?_⟩
    intro D h
    by_cases a : wins p D
    · obtain ⟨_,l,w⟩ := included a
      exact ⟨_,l,w.mono subset_union_left⟩
    obtain ⟨_,l,w⟩ := ih.2 D (mem_filter.mpr ⟨h,a⟩)
    exact ⟨_,l,w.mono subset_union_right⟩

theorem total_cost (ok : Spans G K (2*G.W) S) (m : T ⊆ demand G S)
    (h : Run G T H) (Z : Finset V) :
    (H.card:ℝ) ≤ charge G S K Z * harm T.card := by
  induction h with
  | empty => simp [harm]
  | @buy T p H best r _ ih =>
    have u := ih ((filter_subset ..).trans m)
    have q := ratio ok m best Z
    have a := harm_step (pending T p).card (taken T p).card
    rw [counts] at a
    have eq : ((edges G p).card:ℝ) ≤ (charge G S K Z:ℝ)*(harm T.card-harm (pending T p).card) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt r) : (0:ℝ) < T.card)
      exact q.trans ((mul_le_mul_of_nonneg_right a (by positivity)).trans_eq (by ring))
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le ..)).trans
    rw [Nat.cast_add]
    linarith only [u,eq]

end
end MLWAS.Continuous.Cut

