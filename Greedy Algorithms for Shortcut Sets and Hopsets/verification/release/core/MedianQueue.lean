import QueueLaw
namespace ShortcutRAM.Queue
open GreedyShortcuts PathOutput PathFour PathBlocks
def putEdge (i j : ℕ) (e : Pair) := i < j ∧ e = (i,j)
def mid (p : ℕ → ℕ) : Schedule where
  active x := decide (1 < x.2)
  charge x := x.2
  children x := [(x.1,x.2/2),(x.1+x.2/2+1,x.2-x.2/2-1)]
  localEdge x e :=
    (∃ i < x.2/2, putEdge (p (x.1+i)) (p (x.1+x.2/2)) e) ∨
    ∃ j < x.2-x.2/2-1, putEdge (p (x.1+x.2/2)) (p (x.1+x.2/2+1+j)) e

def med (p : ℕ → ℕ) (e : Pair) (d a k : ℕ) := e ∈ (PathOutput.median p d a k).output
theorem med_step (p : ℕ → ℕ) (e : Pair) (d a k : ℕ) (hk : 1 < k) :
    med p e (d+1) a k ↔ (mid p).localEdge (a,k) e ∨
      med p e d a (k/2) ∨ med p e d (a+k/2+1) (k-k/2-1) := by
  unfold med
  rw [PathOutput.median,ite_eq_right (by omega : ¬k ≤ 1)]
  simp [mid,putEdge,mem_loop,Nat.add_assoc,Nat.sub_sub,or_assoc]

theorem med_off (p : ℕ → ℕ) (e : Pair) (d a k : ℕ) (hk : k ≤ 1) :
    ¬med p e d a k := by
  cases d <;> simp [med,PathOutput.median,hk]

theorem med_unique (p : ℕ → ℕ) (e : Pair) (d t a k : ℕ)
    (hd : k ≤ 2^d) (ht : k ≤ 2^t) : med p e d a k ↔ med p e t a k := by
  induction d generalizing t a k with
  | zero =>
    have le : k ≤ 1 := hd
    exact iff_of_false (med_off _ _ _ _ _ le) (med_off _ _ _ _ _ le)
  | succ d ih =>
    by_cases h : k ≤ 1
    · exact iff_of_false (med_off _ _ _ _ _ h) (med_off _ _ _ _ _ h)
    cases t with
    | zero => exact (h ht).elim
    | succ t =>
      rw [pow_succ] at hd ht
      rw [med_step _ _ _ _ _ (by omega),med_step p e t a k (by omega),
        ih t a (k/2) (by omega) (by omega),ih t (a+k/2+1) (k-k/2-1) (by omega) (by omega)]

def targetM (p : ℕ → ℕ) (e x : Pair) := med p e x.2 x.1 x.2
theorem med_law (p : ℕ → ℕ) (e : Pair) (n : ℕ) :
    Law (mid p) (fun x => x.1+x.2 ≤ n) (targetM p e) e := by
  constructor
  · intro x _ hx
    simp [mid] at hx
    exact med_off _ _ _ _ _ hx
  · rintro ⟨a,k⟩ h ha y hy
    simp [mid] at h ha hy
    rcases hy with rfl|rfl <;> dsimp <;> omega
  · rintro ⟨a,k⟩ _ ha
    simp [mid,bill] at *
    omega
  · rintro ⟨a,k⟩ _ ha
    simp [mid] at ha
    have hv : k ≤ 2^k := (Nat.lt_two_pow_self (n:=k)).le
    have hd : k ≤ 2^(k+1) := by rw [pow_succ]; omega
    unfold targetM
    dsimp only
    rw [med_unique p e k (k+1) a k hv hd,med_step p e k a k ha]
    simp only [mid,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
    rw [med_unique p e k (k/2) a (k/2) (by omega) Nat.lt_two_pow_self.le,
        med_unique p e k (k-k/2-1) (a+k/2+1) (k-k/2-1) (by omega) Nat.lt_two_pow_self.le]

theorem median_fifo (p : ℕ → ℕ) (e : Pair) (k n d : ℕ) (hk : k ≤ 2*n) (hd : k ≤ 2^d) :
    (mid p).run (2*n) ((mid p).keep (0,k)) e ↔ med p e d 0 k :=
  ((med_law p e (2*n)).root (0,k) (by simpa) (2*n) hk).trans
    (med_unique _ _ _ _ _ _ Nat.lt_two_pow_self.le hd)
end ShortcutRAM.Queue
