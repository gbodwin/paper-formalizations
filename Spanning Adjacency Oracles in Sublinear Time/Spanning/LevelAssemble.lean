import Spanning.LevelDecode
import Spanning.LevelTransport

namespace Spanning.Levels
open Finset Shuffle
variable {n k p M : ℕ} {I : Input n} {m : Vertex n → ℕ}

theorem decode_safe (I : Input n) (v w : Vertex n) (k : ℕ) (t : List ℕ)
    (h : w ∈ (decodeList I v k t).val) : w ∈ I.neighbors v := by
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? e

def decodedRows (I : Input n) (m : Vertex n → ℕ) (s : Slips n k)
    (i : ℕ) (v : Vertex n) :=
  if h : i < k+1 then (decodeList I v (m v) (s ⟨i,h⟩ v)).val else []

def schedule (I : Input n) (m : Vertex n → ℕ) (a : Marks n k) (s : Slips n k) :
    Schedule I where
  rounds := k+1
  positive := Nat.succ_pos k
  selected := readMarks a
  sample := decodedRows I m s
  valid i v w h := by
    unfold decodedRows at h
    split at h
    · exact decode_safe I v w _ _ h
    · contradiction

theorem schedule_eq {s : Slips n k} (h : s ∈ inputRanks I k)
    (m : Vertex n → ℕ) (a : Marks n k) :
    schedule I m a (fun i => shorten m (s i)) = plan I (a,rankRead I m s) := by
  have eq : decodedRows I m (fun i => shorten m (s i)) = readRows I (rankRead I m s) := by
    funext i v
    unfold decodedRows readRows
    split
    · rename_i b
      have t : s ⟨i,b⟩ v ∈ Shuffle.tapes I v :=
        Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h ⟨i,b⟩) v
      simp only [shorten,short_list]
      exact (decode_list t _).1
    · rfl
  simp only [schedule,plan,eq]

def realize (I : Input n) (p : ℕ) (m : Vertex n → ℕ) (x : InputData n k) :=
  (gridRead p x.1).map fun a => schedule I m a x.2

theorem realize_eq {x : InputData n k} (h : x ∈ tickets I k M)
    {y : Tape n k} (e : unpack I p m x = some y) :
    realize I p m (clipAll m x) = some (plan I y) := by
  obtain ⟨a,b⟩ := y
  obtain ⟨g,r⟩ := both_iff.mp e
  have eq := Option.some.inj r
  subst b
  simp only [realize,clipAll,g,Option.map_some,schedule_eq (mem_product.mp h).2]

end Spanning.Levels
