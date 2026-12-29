prelude
import Cancel
namespace TraceBound
open LocalGraph JointCover
variable {n b : Nat}

def chain (x : V n) : List (V n) → List (E n)
  | [] => []
  | z::w => key x z :: chain z w
def fresh (seen : List (V n)) : List (V n) → Nat
  | [] => 0
  | z::w => fresh (z::seen) w + if z ∈ seen then 0 else 1
def last (x : V n) : List (V n) → V n
  | [] => x
  | z::w => last z w

theorem chain_length (x : V n) (w : List (V n)) : (chain x w).length = w.length := by
  induction w generalizing x <;> simp_all [chain]

theorem discovery (w : List (V n)) (seen : List (V n)) (x : V n) (hx : x ∈ seen) :
    ∃ s : List (E n), s.Nodup ∧ s.length = fresh seen w ∧
      ∀ a ∈ s, a ∈ chain x w ∧ a.1 ≠ a.2 ∧ ¬(a.1 ∈ seen ∧ a.2 ∈ seen) := by
  induction w generalizing x seen with
  | nil => exact ⟨[],by simp [fresh]⟩
  | cons z w ih =>
    obtain ⟨s,hd,hl,h⟩ := ih (z::seen) z (.head _)
    have hs (a) (ha : a ∈ s) : a ∈ chain x (z::w) ∧ a.1 ≠ a.2 ∧ ¬(a.1 ∈ seen ∧ a.2 ∈ seen) :=
      ⟨.tail _ (h a ha).1,(h a ha).2.1,fun e => (h a ha).2.2 ⟨.tail _ e.1,.tail _ e.2⟩⟩
    by_cases hz : z ∈ seen
    · exact ⟨s,hd,by simp [fresh,hz,hl],hs⟩
    have hn : key x z ∉ s := by
      intro he
      apply (h _ he).2.2
      rcases orient x z with h'|h' <;> simp [h',hx]
    refine ⟨key x z :: s,List.nodup_cons.mpr ⟨hn,hd⟩,by simp [fresh,hz,hl],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · have ne : z ≠ x := fun h => hz (h ▸ hx)
      refine ⟨.head _,?_⟩
      rcases orient x z with h'|h' <;> simp [h',ne,Ne.symm ne,hz]
    · exact hs a ha

def words (n : Nat) : Nat → List (List (V n))
  | 0 => [[]]
  | t+1 => (vs n).flatMap fun z => (words n t).map (List.cons z)
theorem len {t : Nat} {w : List (V n)} (hw : w ∈ words n t) : w.length = t := by
  induction t generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ t ih =>
    rw [words] at hw
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp [ih hv]

def toll (b : Nat) (seen w : List (V n)) (k : Nat) :=
  if fresh seen w ≤ k then b^(w.length - fresh seen w) else 0

theorem single {m : Nat} (hb : 0 < b) (x : V n) {w : List (V n)} (hw : w ∈ words n (2*m)) :
    (avg b (chain x w)).natAbs ≤ ((samples n b).length*2^m)*toll b [x] w m := by
  by_cases he : avg b (chain x w) = 0
  · simp [he]
  obtain ⟨s,hd,hl,hs⟩ := discovery w [x] x (.head _)
  obtain ⟨h₁,h₂⟩ := charge hb hd (fun a ha => ⟨(hs a ha).1,(hs a ha).2.1⟩) he
  rw [chain_length] at h₁ h₂
  have := len hw
  have le : s.length ≤ m := by omega
  rw [toll,← hl,ite_eq_left le]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < b^s.length)
  rw [Nat.mul_assoc _ (b^(_-_)),← Nat.pow_add,Nat.sub_add_cancel (by omega),Nat.mul_right_comm _ (2^m)]
  exact Nat.le_trans h₂ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
end TraceBound
