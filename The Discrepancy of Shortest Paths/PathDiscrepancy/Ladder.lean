import PathDiscrepancy.Keys
import PathDiscrepancy.SplitCost

/-! Appendix A, pp. 38–40. Read the ladder from the highest index down
to zero. Switch rows precisely in the columns belonging to X. -/
namespace PathDiscrepancy.Ladder
open Finset Ordered
abbrev V := ℕ × Bool
def grid (u v : V) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ (u.1 = v.1+1 ∨ v.1 = u.1+1))

def path (X : Finset ℕ) (side : Bool) : ℕ → List V
  | 0 => []
  | n+1 => if n ∈ X then (n,side)::(n,!side)::path X (!side) n
      else (n,side)::path X side n

theorem head (X : Finset ℕ) (s : Bool) (n : ℕ) :
    ∃ p, path X s (n+1) = (n,s)::p := by
  rw [path]
  split <;> exact ⟨_,rfl⟩

theorem simple (X : Finset ℕ) (s : Bool) (n : ℕ) :
    (path X s n).Nodup ∧ ∀ u ∈ path X s n, u.1 < n := by
  induction n generalizing s with
  | zero => simp [path]
  | succ n ih =>
    have miss : ∀ a b, (n,a) ∉ path X b n :=
      fun a b h => (Nat.lt_irrefl n) ((ih b).2 (n,a) h)
    rw [path]
    split
    · refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨miss _ _,(ih _).1⟩⟩,?_⟩
      · cases s <;> simp [miss]
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact Nat.lt_succ_self _
      rcases List.mem_cons.mp h with rfl|m
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt ((ih _).2 _ m)
    refine ⟨List.nodup_cons.mpr ⟨miss _ _,(ih _).1⟩,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt ((ih _).2 _ m)

theorem walk (X : Finset ℕ) (s : Bool) (n : ℕ) : (path X s n).IsChain grid := by
  induction n generalizing s with
  | zero => exact .nil
  | succ n ih =>
    have rail : ∀ b, ((n,b)::path X b n).IsChain grid := by
      intro b
      have g := ih b
      cases n with
      | zero => exact .singleton _
      | succ m =>
        obtain ⟨p,e⟩ := head X b m
        rw [e] at g ⊢
        exact List.isChain_cons_cons.mpr ⟨.inr ⟨rfl,.inl rfl⟩,g⟩
    rw [path]
    split
    · exact List.isChain_cons_cons.mpr ⟨.inl ⟨rfl,by cases s <;> simp⟩,rail _⟩
    exact rail _

def weight (c : Sym2 V → Bool) (u v : V) := sign (c s(u,v))
def rung (c : Sym2 V → Bool) (n : ℕ) := c s((n,true),(n,false))
def horizontal (c : Sym2 V → Bool) (s : Bool) : ℕ → ℤ
  | 0 => 0
  | n+1 => weight c (n+1,s) (n,s)

theorem step_cost (c : Sym2 V → Bool) (X : Finset ℕ) (s : Bool) (n : ℕ) :
    cost (weight c) ((n,s)::path X s n) =
    horizontal c s n + cost (weight c) (path X s n) := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨p,e⟩ := head X s n
    rw [e]
    rfl

def value (c : Sym2 V → Bool) (X : Finset ℕ) (s : Bool) (n : ℕ) :=
  cost (weight c) (path X s n)

theorem twins (c : Sym2 V → Bool) (X : Finset ℕ) (n : ℕ) :
    value c X true n + value c X false n =
      2 * linearAnswer (range n) X (rung c) + value c ∅ true n + value c ∅ false n := by
  induction n with
  | zero => simp [value,path,cost,linearAnswer]
  | succ n ih =>
    have eq : weight c (n,false) (n,true) = sign (rung c n) := by
      unfold weight rung
      rw [Sym2.eq_swap]
    have eq' : weight c (n,true) (n,false) = sign (rung c n) := rfl
    unfold value linearAnswer at ih ⊢
    rw [sum_range_succ]
    by_cases mem : n ∈ X
    · rw [show incidence X n = 1 by simp [incidence,mem]]
      simp only [path,mem,↓reduceIte,notMem_empty,one_mul,Bool.not_true,Bool.not_false]
      rw [cost,cost,
        eq,eq',step_cost,step_cost,step_cost,step_cost]
      omega
    rw [show incidence X n = 0 by simp [incidence,mem]]
    simp only [path,mem,↓reduceIte,notMem_empty,zero_mul]
    rw [step_cost,step_cost,step_cost,step_cost]
    omega

end PathDiscrepancy.Ladder
