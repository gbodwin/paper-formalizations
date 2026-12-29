import Restoration.Upper

namespace Restoration
namespace Search
open scoped Classical
noncomputable section

/-- One Boolean query per round. A rejected sentinel lies just after
the last vertex. If the bracket is already tight the midpoint is lo. -/
def bisect (P : ℕ → Prop) (lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel+1 =>
    let mid := (lo+hi)/2
    if P mid then bisect P mid hi fuel else bisect P lo mid fuel

theorem bracket (P : ℕ → Prop) (fuel lo hi : ℕ) (a : P lo) (b : ¬ P hi)
    (ord : lo < hi) (gap : hi-lo ≤ 2^fuel) :
    let y := bisect P lo hi fuel
    lo ≤ y ∧ y < hi ∧ P y ∧ ¬ P (y+1) := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at gap
    have eq : lo+1 = hi := by omega
    exact ⟨le_rfl, ord, a, eq.symm ▸ b⟩
  | succ fuel ih =>
    rw [Nat.pow_succ] at gap
    rw [bisect]
    dsimp only
    split
    · next h =>
      obtain ⟨l, r, ok, bad⟩ := ih _ _ h b (by omega) (by omega)
      exact ⟨le_trans (by omega) l, r, ok, bad⟩
    · next h =>
      have ne : lo ≠ (lo+hi)/2 := fun eq => h (eq ▸ a)
      obtain ⟨l, r, ok, bad⟩ := ih _ _ a h (by omega) (by omega)
      exact ⟨l, lt_of_lt_of_le r (by omega), ok, bad⟩

def endpoint (P : ℕ → ℕ → Prop) (n x : ℕ) :=
  bisect (fun j => j ≤ n ∧ P x j) x (n+1) (n.log2+1)

theorem endpoint_spec {P : ℕ → ℕ → Prop} {n x : ℕ}
    (hx : x ≤ n) (base : P x x) :
    let y := endpoint P n x
    x ≤ y ∧ y ≤ n ∧ P x y ∧ (y < n → ¬ P x (y+1)) := by
  have h := bracket (fun j => j ≤ n ∧ P x j) (n.log2+1) x (n+1)
    ⟨hx, base⟩ (by simp) (by omega) (by have := Nat.lt_log2_self (n := n); omega)
  exact ⟨h.1, h.2.2.1.1, h.2.2.1.2, fun lt a => h.2.2.2 ⟨lt, a⟩⟩

/-- This graph of the endpoint function records exactly one permitted
answer. The greedy structure here imposes no global maximum on P. -/
def Chosen (P : ℕ → ℕ → Prop) (n x y : ℕ) : Prop := endpoint P n x = y

/-- Algorithm 2 returns an ordered list of inclusive endpoint pairs. -/
def run (P : ℕ → ℕ → Prop) (n skip x : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | fuel+1 =>
    let y := endpoint P n x
    (x,y) :: (if y < n then run P n skip (y+skip) fuel else [])

def pieces {P : ℕ → ℕ → Prop} {n skip x : ℕ} (g : Greedy P n skip x) :=
  (List.range (g.m+1)).map fun i =>
    (g.cut i, if i < g.m then g.cut (i+1)-skip else n)

variable {P : ℕ → ℕ → Prop} {n skip x : ℕ}

theorem pieces_prepend {y : ℕ} (g : Greedy P n skip (y+skip)) (le : x ≤ y)
    (adv : x < y+skip) (lt : y < n) (ok : P x y)
    (mx : ∀ z, y < z → z ≤ n → ¬ P x z) :
    pieces (Greedy.prepend g le adv lt ok mx) = (x,y) :: pieces g := by
  unfold pieces
  rw [show (Greedy.prepend g le adv lt ok mx).m = g.m+1 from rfl,
    List.range_succ_eq_map]
  simp [Greedy.prepend, List.map_map, Function.comp_def, g.first]

theorem run_spec (hs : skip ≤ 1) (empty : ∀ i ≤ n, P i i)
    (one : skip = 0 → ∀ i < n, P i (i+1)) (hx : x ≤ n)
    (fuel : ℕ) (enough : n-x < fuel) :
    ∃ g : Greedy (Chosen P n) n skip x,
      run P n skip x fuel = pieces g ∧ g.m ≤ n-x := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    let y := endpoint P n x
    have spec := endpoint_spec hx (empty x hx)
    have le : x ≤ y := spec.1
    have top : y ≤ n := spec.2.1
    by_cases lt : y < n
    · have adv : x < y+skip := by
        by_contra! h
        have hz : skip = 0 := by omega
        have eq : y = x := by omega
        have ok := one hz x (by omega)
        exact spec.2.2.2 lt (by change P x (y+1); rwa [eq])
      obtain ⟨g, out, cost⟩ := ih (x := y+skip) (by omega) (by omega)
      have mx : ∀ z, y < z → z ≤ n → ¬ Chosen P n x z :=
        fun _ hy _ he => hy.ne he
      have chosen : Chosen P n x y := rfl
      refine ⟨Greedy.prepend g le adv lt chosen mx, ?_, ?_⟩
      · rw [pieces_prepend, run]
        simp only [← show y = endpoint P n x from rfl, lt, ↓reduceIte, out]
      · change g.m+1 ≤ n-x
        omega
    · have eq : endpoint P n x = n := show y = n by omega
      refine ⟨Greedy.last hx eq, ?_, Nat.zero_le _⟩
      rw [run]
      simp [eq, pieces, Greedy.last]

theorem rounds (n m : ℕ) (le : m ≤ n) :
    (m+1)*(n.log2+2) ≤ (n+1)*(n+2) :=
  Nat.mul_le_mul (Nat.succ_le_succ le) (Nat.add_le_add_right (Nat.log2_le_self _) _)

end
end Search
end Restoration
