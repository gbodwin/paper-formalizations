import Spanning.LevelNumerical
import Spanning.FixedSupport

namespace Spanning.Levels
open Shuffle Finset
variable {n k j : ℕ} {I : Input n} {m : Vertex n → ℕ}

theorem actual_ticket {z : Toss I k j m} {y : InputData n k}
    (g : (generate I k j m z).val = some y) :
    ∃ x ∈ tickets I k (2^j), y = clipAll m x := by
  rw [generate,(rank_steps ..).1] at g
  exact Random.supported_by _ _ _ (fun f => dealAll_ideal f I (Nat.two_pow_pos j) m) z g

theorem row_size {v : Vertex n} {t : List ℕ} (h : t ∈ Shuffle.tapes I v) (d : ℕ) :
    (decodeList I v d t).val.length ≤ min d (I.degree v) := by
  have c := (mem_powersetCard.mp (sample_ok h d).2.2.2).2
  change _ = min d (Color.deg I.graph v) at c
  rw [Scan.degree_match] at c
  rw [(decode_list h d).1,← List.toFinset_card_of_nodup ((I.unique v).filter _),← c]
  apply card_le_card
  intro w hw
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hw)).2

theorem populated {s : Slips n k} (h : s ∈ inputRanks I k)
    (m : Vertex n → ℕ) (a : Marks n k) :
    reads (schedule I m a (fun i => shorten m (s i))) (k+1) ≤
      (k+1)*(∑ v, min (m v) (I.degree v)) := by
  rw [reads,← Fin.sum_univ_eq_sum_range]
  apply le_trans _ (show (∑ _ : Fin (k+1), ∑ v, min (m v) (I.degree v)) =
      (k+1)*(∑ v, min (m v) (I.degree v)) by simp).le
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro v _
  have t : s i v ∈ Shuffle.tapes I v :=
    Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h i) v
  simp only [schedule,decodedRows,dite_eq_left i.isLt,shorten,short_list]
  exact row_size t _

end Spanning.Levels
