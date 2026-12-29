import Spanning.PairSet

namespace Spanning.PairSet
open RAM
variable {n : ℕ}

/-- With three separate banks of word cells, the same address
bound suffices in each. -/
def cap (n : ℕ) := 2^(height n + Nat.clog 2 n + 3)-1

theorem capacity (n : ℕ) :
    n*n*(height n+1) ≤ cap n ∧ 2^height n ≤ cap n := by
  let L := Nat.clog 2 n
  have le : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have a := Nat.lt_two_pow_self (n := L)
  have b : height n+1 ≤ 3*2^L := by change L+L+1 ≤ _; omega
  have c : 0 < 2^height n * 2^L := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have d : 2^height n ≤ 2^height n * 2^L := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  change _ ≤ 2^(height n + L + 3)-1 ∧ _ ≤ 2^(height n + L + 3)-1
  rw [pow_add,pow_add]
  refine ⟨(Nat.mul_le_mul (Nat.mul_le_mul le le) b).trans ?_,by omega⟩
  rw [show 2^L*2^L = 2^height n from (pow_add 2 L L).symm,
    show 2^height n*(3*2^L) = 3*(2^height n*2^L) by ring]
  omega

noncomputable def table (s : Graph (Vertex n)) := (write s.toList).val

theorem member (s : Graph (Vertex n)) (e : Edge n) :
    read (table s) e = true ↔ e ∈ s := (read_write ..).trans Finset.mem_toList

def Secure (H : Heap) (n : ℕ) :=
  ∀ e : Edge n, Safe H (cap n) (route (height n)) (regs H e)

theorem secure_table (s : Graph (Vertex n)) : Secure (table s) n := by
  intro e
  obtain ⟨t,h,_⟩ := represents s.toList
  have size : s.card ≤ n*n := by
    simpa [Vertex] using Finset.card_le_univ s
  have top : (table s).top ≤ cap n := by
    rw [table,(write_cost _).1,Finset.length_toList]
    exact (Nat.mul_le_mul_right _ size).trans (capacity n).1
  apply route_safe (t := t) h
  exact ⟨top,le_rfl,(fits e).le.trans (capacity n).2,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

end Spanning.PairSet
