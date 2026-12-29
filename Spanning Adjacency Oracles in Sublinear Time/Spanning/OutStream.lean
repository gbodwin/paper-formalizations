import Spanning.OutHolm
import Spanning.OutGreedy
import Spanning.LevelIssue

namespace Spanning.Out
open Finset Shuffle Levels
variable {n r d : ℕ} {I : Input n}

abbrev Runs (n r : ℕ) := Fin r → Ranks n

def listed (I : Input n) (d : ℕ) (z : Runs n r) :=
  (List.finRange r).flatMap fun i =>
    (List.finRange n).flatMap fun v =>
      (sample I v d (z i v)).out.map (key v)

theorem listed_eq (I : Input n) (d : ℕ) (z : Runs n r) :
    (listed I d z).toFinset = combined unionRows (fun i => batch I d (z i)) := by
  ext e
  simp only [listed,List.mem_toFinset,List.mem_flatMap,List.mem_map,List.mem_finRange,
    combined,unionRows,mem_biUnion,mem_univ,true_and,mem_image,batch]

theorem flat_cap {X Y : Type} (l : List X) (f : X → List Y) (a : ℕ)
    (bound : ∀ i, (f i).length ≤ a) : (l.flatMap f).length ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm _ a]
    exact Nat.add_le_add (bound i) ih

theorem listed_size {z : Runs n r} (h : z ∈ Spanning.tapes (allTapes I) r) (d : ℕ) :
    (listed I d z).length ≤ r*(n*d) := by
  unfold listed
  apply le_trans (flat_cap _ _ (n*d) ?_) (by simp)
  intro i
  apply le_trans (flat_cap _ _ d ?_) (by simp)
  intro v
  have t : z i v ∈ Shuffle.tapes I v :=
    Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h i) v
  rw [List.length_map,(sample_ok t d).1,List.length_take]
  exact min_le_left _ _

theorem listed_short (I : Input n) (d : ℕ) (z : Runs n r) :
    listed I d (fun i => shorten (fun _ => d) (z i)) = listed I d z := by
  simp only [listed,shorten,sample,List.take_take,min_self]

end Spanning.Out
