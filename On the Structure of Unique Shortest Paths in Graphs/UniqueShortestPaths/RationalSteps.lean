import UniqueShortestPaths.Boundary

/-! §2.3. Count all steps of a word, even a diagonal step. Clear
denominators once. The state records the number of remaining vertices
and the histogram of step counts in integral units of mass. Each actual
move induces a transition below. Forgetting labels allows more moves,
so a bound in this abstraction also bounds every legal run. -/
namespace UniqueShortestPaths.RationalSteps
open Finset

theorem denominator {I : Type*} [Fintype I] (w : I → ℚ) (h : ∀ i, 0 ≤ w i) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ n : ℕ, (d : ℚ) * w i = n := by
  refine ⟨∏ i, (w i).den, prod_pos fun i _ => (w i).den_pos, fun i => ?_⟩
  obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun j => (w j).den) (mem_univ i)
  have hn : 0 ≤ (w i).num := Rat.num_nonneg.mpr (h i)
  refine ⟨k * (w i).num.toNat,?_⟩
  rw [hk, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc, Rat.den_mul_eq_num, Nat.cast_mul]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hn).symm

theorem scale (d x y : ℚ) (h : 0 ≤ d) :
    d * min x y = min (d*x) (d*y) ∧ d * (x - min x y) = d*x - min (d*x) (d*y) := by
  rw [mul_sub, mul_min_of_nonneg _ _ h]
  exact ⟨rfl,rfl⟩

def charge (n : ℕ) := if n = 0 then 1 else 2*n-1

/-- A profile counts copies of each length. The additive valuation is
independent of the order of copies and of how equal words are grouped. -/
abbrev Profile := Multiset ℕ
abbrev State := ℕ × Profile

def block (m n : ℕ) : Profile := Multiset.replicate m n
def value (s : State) := s.1 + (s.2.map charge).sum

theorem block_cost (m n : ℕ) : ((block m n).map charge).sum = m * charge n := by
  simp [block,Multiset.sum_replicate]

inductive Move : State → State → Prop
  | isolated (k : ℕ) (s : Profile) : Move (k+1,s) (k,s)
  | erase (k m n : ℕ) (s : Profile) (hm : 0 < m) (hn : n ≤ 1) :
      Move (k,s + block m n) (k,s)
  | split (k m a b : ℕ) (s : Profile) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
      Move (k,s + block m (a+b)) (k,s + block m a + block m b)
  | skip (k m a b : ℕ) (s : Profile) (hm : 0 < m) (ha : 0 < a) (hb : 1 < b) :
      Move (k,s + block m a + block m b) (k,s + block m (a+b-1))

theorem decreases {s t : State} (h : Move s t) : value t < value s := by
  cases h with
  | isolated => simp only [value]; omega
  | erase k m n s hm hn =>
    have hc : charge n = 1 := by unfold charge; split <;> omega
    simp [value,block_cost,hc,hm]
  | split k m a b s hm ha hb =>
    have hc : charge (a+b) = charge a + charge b + 1 := by
      unfold charge; split_ifs <;> omega
    simp only [value,Multiset.map_add,Multiset.sum_add,block_cost,hc,mul_add,mul_one]
    omega
  | skip k m a b s hm ha hb =>
    have hc : charge a + charge b = charge (a+b-1) + 1 := by
      unfold charge; split_ifs <;> omega
    have h' := congrArg (m * ·) hc
    simp only [mul_add,mul_one] at h'
    simp only [value,Multiset.map_add,Multiset.sum_add,block_cost]
    omega

theorem bound (s : ℕ → State) (n : ℕ) (h : ∀ i < n, Move (s i) (s (i+1))) :
    value (s n) + n ≤ value (s 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have hlt := decreases (h n (by omega))
    omega

theorem terminates (s : ℕ → State) : ¬ ∀ i, Move (s i) (s (i+1)) := by
  intro h
  have := bound s (value (s 0)+1) fun i _ => h i
  omega

/-- The two admissible pieces are shorter, including when the original
was already a closed walk. The full pair of endpoints is never a split. -/
theorem proper_split {V : Type*} (l m r : List V) (x : V) (h : l ≠ [] ∨ r ≠ []) :
    let original := l ++ (x :: m ++ [x]) ++ r
    let a := l ++ [x] ++ r
    let b := x :: m ++ [x]
    a.length < original.length ∧ b.length < original.length ∧
    (a.length-1) + (b.length-1) = original.length-1 := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  simp only [← List.length_pos_iff] at h
  omega

theorem diagonal_skip :
    let p := [0,1,1,2]
    let q := [1,3,1]
    let u := [0] ++ q ++ [2]
    p = [0] ++ [1,1] ++ [2] ∧ q.head? = q.getLast? ∧
    p.head? ≠ p.getLast? ∧ u.head? ≠ u.getLast? ∧ p.length < u.length := by
  decide +kernel


/-- Trichotomy for the actual words. An ordinary terminal word has no
repeats. A terminal cycle repeats only its initial vertex at the end. -/
theorem split_or_done {V : Type*} (w : List V) :
    w.Nodup ∨
    (∃ x m, w = x :: m ++ [x] ∧ (m ++ [x]).Nodup) ∨
    ∃ x l m r, w = l ++ (x :: m ++ [x]) ++ r ∧ (l ≠ [] ∨ r ≠ []) := by
  induction w with
  | nil => exact .inl (by simp)
  | cons a w ih =>
    rcases ih with h|⟨x,m,rfl,_⟩|⟨x,l,m,r,rfl,_⟩
    · by_cases ha : a ∈ w
      · obtain ⟨m,r,hr⟩ := List.append_of_mem ha
        cases r with
        | nil => exact .inr (.inl ⟨a,m,by simp [hr],by simpa [hr] using h⟩)
        | cons b r => exact .inr (.inr ⟨a,[],m,b::r,by simp [hr],.inr (by simp)⟩)
      exact .inl (List.nodup_cons.mpr ⟨ha,h⟩)
    · exact .inr (.inr ⟨x,[a],m,[],by simp,.inl (by simp)⟩)
    · exact .inr (.inr ⟨x,a::l,m,r,by simp,.inl (by simp)⟩)

/-- A compatible skip merge consumes one step of its host and every
step of the inserted word. The untouched part includes any excess mass. -/
theorem lengths {V : Type*} (l m r : List V) (x y : V) (hm : m ≠ []) :
    let a := (l ++ [x,y] ++ r).length - 1
    let b := (x :: m ++ [y]).length - 1
    0 < a ∧ 1 < b ∧ (l ++ (x :: m ++ [y]) ++ r).length - 1 = a+b-1 := by
  have := List.length_pos_iff.mpr hm
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

end UniqueShortestPaths.RationalSteps
