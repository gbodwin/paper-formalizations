import PathDiscrepancy.Alignment
import Rounding
import Spread

/- Concrete row indices, starts, Gram multiplicities and nearest picks for CP15. -/
namespace PathDiscrepancy.Grid.Dyadic.Net
open Finset

def dir (k i : ℕ) := i % count k
def rises (k d i : ℕ) := line d (dir k i)
def row (k d : ℕ) := rows (layers k) (start k) (rises k d)
def through (k d : ℕ) (v w : Node) :=
  (range (number k)).filter (fun i => v ∈ row k d i ∧ w ∈ row k d i)

theorem load_eq (k d : ℕ) (v w : Node) :
    loads k (rises k d) v w = (through k d v w).card := by
  rw [show (through k d v w).card = ∑ _i ∈ through k d v w, (1:ℕ) by simp]
  unfold loads gram through
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  change bitMatrix (row k d) i v * bitMatrix (row k d) i w = _
  by_cases a : v ∈ row k d i <;> by_cases b : w ∈ row k d i <;> simp [bitMatrix,a,b]

theorem walk_eq {f : ℕ → ℕ} {v : Node} {n s y : ℕ}
    (h : v ∈ gridWalk f s y n) : v.2 + pref f s = y + pref f v.1 := by
  induction n generalizing s y with
  | zero =>
    rw [gridWalk,List.mem_singleton] at h
    subst v; rfl
  | succ n ih =>
    rw [gridWalk,List.mem_cons] at h
    rcases h with rfl | later
    · rfl
    have e := ih later
    rw [pref] at e
    omega

theorem height_eq {k d i : ℕ} {v : Node} (h : v ∈ row k d i) :
    v.2 = start k i + pref (line d (dir k i)) v.1 := by
  have h' : v ∈ gridWalk (rises k d i) 0 (start k i) (layers k - 1) :=
    List.mem_toFinset.mp h
  exact walk_eq h'

theorem inject (k d : ℕ) (v w : Node) : Set.InjOn (dir k) (through k d v w) := by
  intro i hi j hj e
  have a := height_eq (k := k) (d := d) (i := i) (v := v) (mem_filter.mp hi).2.1
  have b := height_eq (k := k) (d := d) (i := j) (v := v) (mem_filter.mp hj).2.1
  rw [e] at a
  have st : start k i = start k j := Nat.add_right_cancel (a.symm.trans b)
  unfold start at st
  unfold dir at e
  have eq := Nat.div_add_mod i (count k)
  rw [st,e,Nat.div_add_mod] at eq
  exact eq.symm

theorem peak (k d : ℕ) (v : Node) : loads k (rises k d) v v ≤ count k := by
  rw [load_eq]
  apply le_trans _ (card_range (count k)).le
  apply card_le_card_of_injOn (dir k) _ (inject k d v v)
  intro i _
  exact mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))

theorem two_heights {k d i : ℕ} {v w : Node} (m : i ∈ through k d v w) :
    v.2 = start k i + pref (line d (dir k i)) v.1 ∧
    w.2 = start k i + pref (line d (dir k i)) w.1 :=
  ⟨height_eq (mem_filter.mp m).2.1,height_eq (mem_filter.mp m).2.2⟩

theorem forward (k d : ℕ) (v w : Node) (ord : v.1 ≤ w.1) :
    gap v.1 w.1 * loads k (rises k d) v w ≤ max (4*2^d) (gap v.1 w.1) := by
  rw [load_eq]
  apply spread (s := v.1) (d := d) (inject k d v w)
  intro i hi j hj
  have eq : v.1 + gap v.1 w.1 = w.1 := by unfold gap; omega
  rw [eq]
  obtain ⟨a,b⟩ := two_heights hi
  obtain ⟨c,e⟩ := two_heights hj
  omega

theorem overlap (k d : ℕ) (v w : Node) :
    gap v.1 w.1 * loads k (rises k d) v w ≤ max (4*2^d) (gap v.1 w.1) := by
  rcases le_total v.1 w.1 with l|r
  · exact forward k d v w l
  rw [show gap v.1 w.1 = gap w.1 v.1 by unfold gap; omega,
      show loads k (rises k d) v w = loads k (rises k d) w v by
        rw [load_eq,load_eq]; simp only [through,and_comm]]
  exact forward k d w v r

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def shift (R : Type*) [Field R] (d : ℕ) : ℕ → R
  | 0 => 0
  | i+1 => shift R d i + delta R (2^d) (rev d i)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_eq (d i : ℕ) :
    shift R d (i+1) - shift R d i = delta R (2^d) (rev d i) := by
  rw [shift,add_sub_cancel_left]

theorem nearest {k d : ℕ} (mesh_eq : mesh k = 2^d) (pos : 0 < d) (i : ℕ) :
    picks (shift R d) (direction R k i) (layers k) (cap k) (rises k d i) := by
  have even : 2^d%2 = 0 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [pow_succ]; omega
  have less : dir k i ≤ (cap k - 1)*2^d := by
    rw [← mesh_eq]
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
  have kpos : 0 < k := by
    by_contra! h
    rw [show k=0 by omega] at mesh_eq
    simp [mesh,layers,Ne.symm (Nat.two_pow_pos d).ne'] at mesh_eq
  have big : 1 ≤ cap k := Nat.mul_pos (by decide) (Nat.pow_pos kpos)
  have bd : 2^d+dir k i ≤ cap k*2^d := by
    rw [Nat.sub_mul,one_mul] at less
    have h := Nat.mul_le_mul_right (2^d) big
    rw [one_mul] at h
    omega
  intro t _
  refine ⟨cap_bound (small d t) bd,?_⟩
  intro m _
  rw [step_eq,direction,mesh_eq]
  exact unique (close (small d t) even (dir k i)) m

theorem exponent {a : ℕ} (ha : 5 ≤ a) : 12+a < 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

theorem mesh_power {a : ℕ} (ha : 5 ≤ a) : mesh (2^a) = 2^(2^a-12-a) := by
  have h := exponent ha
  have eq : 2^(2^a) = 2^(2^a-12-a)*(4096*2^a) := by
    rw [show 4096 = 2^12 by decide, ← pow_add, ← pow_add]
    congr 1
    omega
  unfold mesh layers
  rw [eq,Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))]

/-- Explicit sample for every a ≥ 5, over any linearly ordered field. -/
def sample (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : ℕ) (ha : 5 ≤ a) : Sample R (2^a) := by
  let k := 2^a
  let d := 2^a-12-a
  have eq : mesh k = 2^d := mesh_power ha
  have pos : 0 < d := by have := exponent ha; unfold d; omega
  refine ⟨shift R d,rises k d,?_,fun i _ => nearest eq pos i,fun v _ => peak k d v,?_⟩
  · intro i _
    rw [step_eq]
    exact unit (small d i)
  intro v w _
  apply (overlap k d v w).trans
  apply max_le_max _ le_rfl
  change 4*2^d ≤ 16*mesh k*(4*k)
  rw [eq]
  have kp : 0 < k := Nat.two_pow_pos a
  exact le_trans (by omega : 4*2^d ≤ 16*2^d) (Nat.le_mul_of_pos_right _ (by omega))

end PathDiscrepancy.Grid.Dyadic.Net
