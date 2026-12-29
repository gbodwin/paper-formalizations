import Spanning.OutStream

namespace Spanning.Out
open Finset Shuffle Levels
variable {n d r c C M : ℕ} {I : Input n}

theorem listed_sub {z : Runs n r} (h : z ∈ Spanning.tapes (allTapes I) r) (d : ℕ) :
    (listed I d z).toFinset ⊆ I.graph := by
  rw [listed_eq]
  intro e he
  obtain ⟨i,_,a⟩ := mem_biUnion.mp he
  exact rows_subset I ((uniform_batch I d).safe _ (Fintype.mem_piFinset.mp h i)) a

def Quality (I : Input n) (d M : ℕ) (z : Runs n r) :=
  let xs := listed I d z
  let s := sweep State.start xs
  xs.length ≤ r*(n*d) ∧ Spans I.graph (State.output I.graph s) ∧
    (State.output I.graph s).card ≤ n-1+M

theorem quality_ok {z : Runs n r} (h : z ∈ Spanning.tapes (allTapes I) r)
    (ok : (crossing I.graph (listed I d z).toFinset).card ≤ M) : Quality I d M z := by
  obtain ⟨a,b⟩ := sweep_graph _ (listed_sub h d)
  rw [Fintype.card_fin] at b
  exact ⟨listed_size h d,a,b.trans (Nat.add_le_add_left ok _)⟩

open Classical in
theorem repeated (source : Holm c C) (I : Input n) (hn : 2 ≤ n) (r : ℕ)
    (dp : 0 < d) (cut : c*Nat.clog 2 n ≤ d) (enough : 2*C*n ≤ d*(M+1)) :
    let E := Spanning.tapes (allTapes I) r
    2^r*(E.filter fun z => ¬Quality I d M z).card ≤ E.card := by
  intro E
  have u := EvenMap.parallel (J := Fin r) (D := fun _ => allTapes I)
    (T := fun _ => pool I.graph d) (g := fun _ => batch I d)
    (c := fun _ => ∏ v, factor (I.degree v) d) (fun _ => uniform_batch I d)
  have t := u.transfer (p := fun w => M < (crossing I.graph (combined unionRows w)).card)
    (k_out_tail source I hn r dp cut enough)
  apply le_trans _ t
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨h,bad⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨h,lt_of_not_ge fun a => bad (quality_ok h ?_)⟩
  rw [listed_eq]
  exact a

end Spanning.Out
