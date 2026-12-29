import Final.Mark
open SimpleGraph Finset Amplification
open scoped Classical
namespace Final
noncomputable section
variable {V : Type} {G : SimpleGraph V} {s t : V}
structure Chain (G : SimpleGraph V) (s t : V) (A : Finset (V × V)) : Prop where
  valid : Uses G A
  exactPath : ∀ H : SimpleGraph V, Uses H A → H.edist s t ≤ G.edist s t
  rank : ∀ a ∈ A, G.dist a.1 t ≤ G.dist s t
  unique : Set.InjOn (fun a : V × V => G.dist a.1 t) ↑A
  reroute : ∀ a ∈ A, ∀ x, (x = a.1 ∨ G.Adj x a.1) ∨ (x = a.2 ∨ G.Adj x a.2) → G.edist s x + G.edist x t ≤ G.edist s t + 2

theorem chains (G : SimpleGraph V) (s t : V) :
    ∃ A, Chain G s t A := by
  induction hd0 : G.dist s t using Nat.strong_induction_on generalizing s with
  | h d ih =>
    by_cases hr : G.Reachable s t
    · by_cases hn : s = t
      · subst s
        exact ⟨∅, by constructor <;> simp [Uses, Set.InjOn]⟩
      obtain ⟨u,e,hd⟩ := descent hr hn
      obtain ⟨A,R⟩ := ih _ (by omega : G.dist u t < d) _ rfl
      have lower (a) (ha : a ∈ A) : G.dist a.1 t < G.dist s t :=
        (R.rank a ha).trans_lt (by omega)
      refine ⟨insert (s,u) A, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|h
        · exact e
        · exact R.valid _ h
      · intro H h
        rw [step_eq hr e hd]
        exact (via_step (h _ (mem_insert_self ..)) t).trans
          (add_le_add_right (R.exactPath H fun a ha => h a (mem_insert_of_mem ha)) _)
      · intro a ha
        rcases mem_insert.mp ha with rfl|h
        · exact le_rfl
        · exact (lower a h).le
      · intro a ha b hb heq
        change G.dist a.1 t = G.dist b.1 t at heq
        rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
        · rfl
        · exact ((lower b hb).ne heq.symm).elim
        · exact ((lower a ha).ne heq).elim
        · exact R.unique ha hb heq
      · intro a ha x hx
        rcases mem_insert.mp ha with rfl|ha
        · change (x = s ∨ G.Adj x s) ∨ (x = u ∨ G.Adj x u) at hx
          have base := step_eq hr e hd
          rcases hx with (rfl|hs)|(rfl|hu)
          · simp
          · rw [edist_eq_one_iff_adj.mpr hs.symm]
            exact (add_le_add_right (via_step hs t) 1).trans_eq (by
              rw [← add_assoc, one_add_one_eq_two, add_comm])
          · rw [edist_eq_one_iff_adj.mpr e,base]
            exact le_self_add
          · calc
              _ ≤ (1 + G.edist u x) + (1 + G.edist u t) :=
                add_le_add (via_step e x) (via_step hu t)
              _ = _ := by rw [edist_eq_one_iff_adj.mpr hu.symm,one_add_one_eq_two,base,add_comm]
        · calc
            _ ≤ (1 + G.edist u x) + G.edist x t := add_le_add_left (via_step e x) _
            _ = 1 + (G.edist u x + G.edist x t) := add_assoc ..
            _ ≤ 1 + (G.edist u t + 2) := add_le_add_right (R.reroute a ha x hx) _
            _ = _ := by rw [step_eq hr e hd, add_assoc]
    · exact ⟨∅, by constructor <;> simp [Uses, Set.InjOn, edist_eq_top_of_not_reachable hr]⟩

end
end Final
