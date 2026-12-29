import PartialEFT.Lifts

namespace PartialEFT.Suzuki.Return
variable {K : Type} [Field K]

abbrev Row := List ℕ
def mask : Row → ℕ
  | [] => 0
  | t::r => (1 <<< t) ^^^ mask r

def total (f : ℕ → K) (r : Row) := (r.map f).sum

theorem total_cons (f : ℕ → K) (a : ℕ) (r : Row) :
    total f (a::r) = f a + total f r := rfl

theorem flat (f : ℕ → K) (rows : ℕ → Row) (r : Row) :
    total f (r.flatMap rows) = total (fun i => total f (rows i)) r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [List.flatMap_cons,total_cons,← ih]
    simp [total]

theorem vanish (f : ℕ → K) {r : Row} (h : ∀ t ∈ r, f t = 0) : total f r = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact h t ht

def readBits (S : Finset ℕ) (f : ℕ → K) (b : ℕ) :=
  ∑ i ∈ S, if b.testBit i then f i else 0

variable [CharP K 2]

theorem expand (S : Finset ℕ) (f : ℕ → K) (r : Row) (h : ∀ t ∈ r, t ∈ S) :
    readBits S f (mask r) = total f r := by
  induction r with
  | nil => simp [readBits,total,mask]
  | cons a r ih =>
    rw [total_cons,← ih (by simpa using (List.forall_mem_cons.mp h).2)]
    have e : f a = ∑ i ∈ S, if a=i then f i else 0 := by
      simp [h a (by simp)]
    unfold readBits
    rw [e,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mask,Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    by_cases q : a=i
    · subst i
      cases (mask r).testBit a <;> simp [CharTwo.add_self_eq_zero]
    · simp [q]

theorem same (f : ℕ → K) {r s : Row} (e : mask r = mask s) :
    total f r = total f s := by
  let U := r.toFinset ∪ s.toFinset
  rw [← expand U f r (by intro t ht; simp [U,ht]),
    ← expand U f s (by intro t ht; simp [U,ht]),e]

end PartialEFT.Suzuki.Return
