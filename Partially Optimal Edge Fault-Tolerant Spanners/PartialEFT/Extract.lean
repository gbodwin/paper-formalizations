import PartialEFT.Relations
import PartialEFT.Words
namespace PartialEFT.Suzuki.Return

theorem boundedBlock : ∀ i j : Fin 32, ∀ t ∈ (book (i.val*32+j.val)).row, t < 17576 := by
  decide +kernel

theorem bounded (j : ℕ) (hj : j < 1024) : ∀ t ∈ (book j).row, t < 17576 := by
  have h : ∀ t ∈ (book (j/32*32+j%32)).row, t < 17576 :=
    boundedBlock ⟨j/32,by omega⟩ ⟨j%32,by omega⟩
  rwa [show j/32*32+j%32 = j by omega] at h

def six (j : ℕ) : Bool := j==0 || j==1 || j==2 || j==10 || j==11 || j==19
def five (j : ℕ) : Bool := j==0 || j==1 || j==10 || j==11 || j==19
def keep (p : ℕ → Bool) (t : ℕ) := p (first t) && p (second t) && p (third t)
def anchor (t : ℕ) := first t == 0 && second t == 0
def select (i : ℕ) := if i < 10 then i-3 else if i < 19 then i-5 else i-6

theorem elimination : ∀ j : Fin 26, six j.val = false →
    ((book (select j.val)).row.filter anchor) = [j.val] := by decide +kernel

theorem residual : (book 5).row.filter (keep six) = [pack 2 2 2] ∧
    (book 7).row.filter (keep five) =
      [pack 1 1 11,pack 1 19 1,pack 10 10 10,pack 10 11 1] ∧
    (book 8).row.filter (keep five) =
      [pack 1 19 19,pack 10 11 19,pack 11 11 11,pack 19 19 10] ∧
    (book 16).row.filter (keep five) =
      [pack 1 19 11,pack 10 10 19,pack 10 11 11,pack 19 19 1] := by decide +kernel

variable {K : Type} [Field K] {T : Twist K} {v y : Space K}

theorem trim (f : ℕ → K) (q : ℕ → Bool) (r : Row) (h : ∀ t, q t = false → f t = 0) :
    total f (r.filter q) = total f r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases b : q a
    · simp only [List.filter_cons,b,Bool.false_eq_true,ite_false,total_cons,h a b,zero_add,ih]
    · simp only [List.filter_cons,b,ite_true,total_cons,ih]

def Supported (p : ℕ → Bool) (z : Space K) := ∀ j : Fin 26, p j.val = false → z j = 0

theorem six_support {a : K} (ha : a ≠ 0) (e : v = a • unit K 0)
    (h : Relations T book v y) : Supported six y := by
  intro j hj
  have m : ∀ t, anchor t = false → term T v y t = 0 := by
    intro t ht
    unfold anchor at ht
    simp only [term,e,atSlot,unit,Pi.smul_apply,smul_eq_mul,slot,first,second]
    unfold first second at ht
    split_ifs <;> simp ; grind
  have d := h (select j.val) (by unfold select; split_ifs <;> omega)
  rw [← trim _ _ _ m,elimination j hj] at d
  have f : first j.val = 0 := by unfold first; omega
  have g : second j.val = 0 := by unfold second; omega
  have r : slot (third j.val) = j := by ext; simp [slot,third,Nat.mod_eq_of_lt j.isLt]
  simpa [total,term,f,g,atSlot,r,e,unit,ha,show slot 0 = 0 by rfl] using d

theorem restrict_row {p : ℕ → Bool} (h : Supported p y) (q : Relations T book y y)
    (i : ℕ) (hi : i < 1024) :
    total (term T y y) ((book i).row.filter (keep p)) = 0 := by
  rw [trim, q i hi]
  intro t ht
  have a : (slot (first t)).val = first t := by simp [slot,first]
  have b : (slot (second t)).val = second t := by simp [slot,second]
  have c : (slot (third t)).val = third t := by simp [slot,third]
  unfold keep at ht
  unfold term atSlot
  by_cases u : p (first t) = false
  · rw [h (slot (first t)) (by rw [a]; exact u)]; simp
  by_cases v : p (second t) = false
  · rw [h (slot (second t)) (by rw [b]; exact v)]; simp
  rw [h (slot (third t)) (by rw [c]; cases e : p (third t) <;> simp_all)]
  simp

theorem five_support (h : Supported six y) (q : Relations T book y y) :
    Supported five y := by
  have d := restrict_row h q 5 (by decide)
  rw [residual.1,total_cons,packed] at d
  have b : y 2 = 0 := by
    change y 2 * y 2 * T.aut (y 2) + 0 = 0 at d
    simpa using d
  intro j hj
  by_cases e : j=2
  · exact e.symm ▸ b
  exact h j (by simp [six,five] at hj ⊢; omega)

end PartialEFT.Suzuki.Return
