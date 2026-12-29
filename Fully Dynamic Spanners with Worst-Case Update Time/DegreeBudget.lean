import DegreeCoverage
namespace DynamicSpanners.Density
open Regroup Regroup.Link Restore Finset

/-- Epochs count only changes to the overflow graph. -/
def duration (M : ℕ) := M/8 + 1
def near (M N : ℕ) := M ≤ N+duration M ∧ N ≤ M+duration M
def span (n k M : ℕ) := k+1+M/n

theorem two_epochs {M N H : ℕ} (a : near M N) (b : near N H) :
    M ≤ 2*H+4 ∧ H ≤ 2*M+4 := by
  unfold near duration at *
  omega

theorem drain (M : ℕ) : M ≤ 8*duration M := by unfold duration; omega

theorem range_bound {n k M N H : ℕ} (n2 : 2≤n) (a : near M N) (b : near N H) :
    k<span n k M ∧ H ≤ 4*n*span n k M := by
  have t := (two_epochs a b).2
  have q : M < n*(M/n+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.mod_add_div M n
    have := Nat.mod_lt M (by omega : 0<n)
    omega
  have g := Nat.mul_le_mul_left n (by unfold span;omega : M/n+1≤span n k M)
  have l : k<span n k M := lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right ..)
  have p := Nat.zero_lt_of_lt l
  have z := Nat.le_mul_of_pos_right n p
  rw [Nat.mul_assoc]
  exact ⟨l,by omega⟩

theorem price {n k M N H D : ℕ} (n2 : 2≤n) (a : near M N) (b : near N H)
    (z : H≤n*D) (q : k<D) : span n k M ≤ 5*D := by
  have t := (two_epochs a b).1
  have e : M ≤ (2*D+2)*n := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm D n]
    omega
  have lt := Nat.div_le_of_le_mul (e.trans (Nat.mul_comm ..).le)
  unfold span
  omega

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem active {G : Graph V} {k D : ℕ} (h : Degree G D) (m : (extra k G).Nonempty) :
    k < D ∧ (extra k G).card ≤ Fintype.card V*D := by
  obtain ⟨⟨u,v⟩,e⟩ := m
  exact ⟨(unpaid e).trans_le (h u),(card_le_card sdiff_subset).trans (Restore.count h)⟩

theorem panel_cost {G : Graph V} {w : Bank V} {k M N : ℕ} (n2 : 2≤Fintype.card V)
    (a : near M N) (b : near N w.graph.card) (ok : w.ok) :
    (views G w (span (Fintype.card V) k M)).card ≤ 10*Fintype.card V := by
  have t := range_bound (k:=k) n2 a b
  apply (budget (Nat.zero_lt_of_lt t.1) ok).trans
  have e := Nat.mul_le_mul_left 2 t.2
  rw [←Nat.mul_assoc,←Nat.mul_assoc 2 4] at e
  have v := Nat.div_le_of_le_mul (e.trans (Nat.mul_comm ..).le)
  omega
end DynamicSpanners.Density
