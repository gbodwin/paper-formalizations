import PartialEFT.Parity
namespace PartialEFT.Suzuki.Return

def slot (j : ℕ) : Fin 26 := ⟨j%26,by omega⟩
def first (t : ℕ) := (t / 676) % 26
def second (t : ℕ) := (t / 26) % 26
def third (t : ℕ) := t % 26

def pack (a b c : ℕ) :=
  676 * min (a%26) (b%26) + 26 * max (a%26) (b%26) + c%26

theorem unpack (a b c : ℕ) :
    first (pack a b c) = min (a%26) (b%26) ∧
    second (pack a b c) = max (a%26) (b%26) ∧ third (pack a b c) = c%26 := by
  unfold first second third pack
  omega

abbrev Op := ℕ → Row

def pull (M : Op) (t : ℕ) : Row :=
  (M (first t)).flatMap fun i =>
  (M (second t)).flatMap fun j =>
  (M (third t)).map fun k => pack i j k

variable {K : Type} [Field K] (T : Twist K)

def atSlot (v : Space K) (i : ℕ) := v (slot i)
def move (M : Op) (v : Space K) : Space K := fun i => total (atSlot v) (M i.val)
def term (v w : Space K) (t : ℕ) :=
  atSlot v (first t) * atSlot v (second t) * T.aut (atSlot w (third t))

theorem packed (v w : Space K) (i j k : ℕ) :
    term T v w (pack i j k) = atSlot v i * atSlot v j * T.aut (atSlot w k) := by
  obtain ⟨a,b,c⟩ := unpack i j k
  rw [term,a,b,c]
  rcases le_total (i%26) (j%26) with h|h
  · simp [min_eq_left h,max_eq_right h,atSlot,slot]
  · simp [min_eq_right h,max_eq_left h,atSlot,slot]; rw [mul_comm (v _) (v _)]; exact Or.inl rfl

theorem pull_term (M : Op) (v w : Space K) (t : ℕ) :
    total (term T v w) (pull M t) = term T (move M v) (move M w) t := by
  unfold pull
  simp only [flat]
  have a : (slot (first t)).val = first t := by simp [first,slot]
  have b : (slot (second t)).val = second t := by simp [second,slot]
  have c : (slot (third t)).val = third t := by simp [third,slot]
  change _ = total (atSlot v) (M (slot (first t)).val) *
    total (atSlot v) (M (slot (second t)).val) * T.aut (total (atSlot w) (M (slot (third t)).val))
  rw [a,b,c]
  simp only [total,List.map_map,Function.comp_def,packed,List.sum_map_mul_left,
    List.sum_map_mul_right,map_list_sum,mul_assoc]

theorem pull_row (M : Op) (v w : Space K) (r : Row) :
    total (term T v w) (r.flatMap (pull M)) = total (term T (move M v) (move M w)) r := by
  simp only [flat,pull_term]

end PartialEFT.Suzuki.Return
