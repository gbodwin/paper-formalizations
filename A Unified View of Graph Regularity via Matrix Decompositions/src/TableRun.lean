import DPTimeRational
open Finset
namespace GraphRegularity.TableRun
open DPTime
variable {V : Type} [Fintype V] {r : ℕ}

/-- Source-level operations counted here are rational additions (one per summand),
multiplication, division, floor, sign reversal and order tests, and integer equality
tests on the key fields. Both coordinates of a comparison are evaluated even on a
cardinality mismatch. Counters, set/vertex operations and memory are separate. -/
def compareKeys (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ) (U X Y : Finset V) :
    Bool × ℕ :=
  let k := qCode w C d U X
  let l := qCode w C d U Y
  let misses := ∑ i, if k.2 i = l.2 i then 0 else 1
  let cost := 2 + ∑ _i : Fin r × Bool, (U.card+X.card+3 + (U.card+Y.card+3) + 1)
  (decide (k.1 = l.1) && decide (misses = 0), cost)

theorem cmp_iff (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ) (U X Y : Finset V) :
    (compareKeys w C d U X Y).1 ↔ qCode w C d U X = qCode w C d U Y := by
  simp only [compareKeys,Bool.and_eq_true,decide_eq_true_eq,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _),mem_univ,forall_const]
  simp [Prod.ext_iff,funext_iff]

def perCompare (n r : ℕ) := 2 + (2*r)*(4*n+7)

theorem cmp_le (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ) (U X Y : Finset V) :
    (compareKeys w C d U X Y).2 ≤ perCompare (Fintype.card V) r := by
  simp only [compareKeys,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,smul_eq_mul,perCompare]
  have hx := card_le_univ X
  have hy := card_le_univ Y
  have hu := card_le_univ U
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

variable {α β : Type} (cmp : α → α → Bool × ℕ)

/-- Short-circuit a search as soon as an equal key is encountered. -/
def seen (x : α) : List α → Bool × ℕ
  | [] => (false,0)
  | y::ys =>
    let z := cmp x y
    if z.1 then (true,z.2)
    else
      let t := seen x ys
      (t.1,z.2+t.2)

def compress : List α → List α × ℕ
  | [] => ([],0)
  | x::xs =>
    let t := compress xs
    let z := seen cmp x t.1
    (if z.1 then t.1 else x::t.1,t.2+z.2)

variable {p : ℕ}
theorem seen_cost (hc : ∀ x y, (cmp x y).2 ≤ p) (x : α) (xs : List α) :
    (seen cmp x xs).2 ≤ p * xs.length := by
  induction xs with
  | nil => simp [seen]
  | cons y ys ih =>
    rw [seen,List.length_cons,Nat.mul_succ]
    dsimp only
    have h := hc x y
    split <;> dsimp only <;> omega

theorem compress_cost (hc : ∀ x y, (cmp x y).2 ≤ p) (xs : List α) :
    (compress cmp xs).1.length ≤ xs.length ∧ (compress cmp xs).2 ≤ p * xs.length^2 := by
  induction xs with
  | nil => simp [compress]
  | cons x xs ih =>
    have h := (seen_cost cmp hc x (compress cmp xs).1).trans (Nat.mul_le_mul_left _ ih.1)
    rw [compress,List.length_cons]
    dsimp only
    constructor
    · split <;> try simp only [List.length_cons]
      all_goals omega
    · apply (Nat.add_le_add ih.2 h).trans
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by nlinarith)

variable (key : α → β) (spec : ∀ x y, (cmp x y).1 ↔ key x = key y)
include spec
theorem seen_iff (x : α) (xs : List α) :
    (seen cmp x xs).1 ↔ key x ∈ xs.map key := by
  induction xs with
  | nil => simp [seen]
  | cons y ys ih =>
    rw [seen]
    dsimp only
    split
    · rename_i h
      simp [(spec x y).mp h]
    · rename_i h
      simpa [mt (spec x y).mpr h] using ih

theorem compress_keys (xs : List α) :
    (compress cmp xs).1 ⊆ xs ∧ ((compress cmp xs).1.map key).Nodup ∧
    ∀ x ∈ xs, ∃ y ∈ (compress cmp xs).1, key y = key x := by
  induction xs with
  | nil => simp [compress]
  | cons x xs ih =>
    rw [compress]
    dsimp only
    have h := seen_iff cmp key spec x (compress cmp xs).1
    split
    next yes =>
      refine ⟨fun _ h => List.mem_cons_of_mem _ (ih.1 h),ih.2.1,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hh
      · exact List.mem_map.mp (h.mp yes)
      exact ih.2.2 z hh
    next no =>
      refine ⟨List.cons_subset_cons _ ih.1,?_,?_⟩
      · rw [List.map_cons,List.nodup_cons]
        exact ⟨mt h.mpr no,ih.2.1⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hh
      · exact ⟨_,List.mem_cons_self,rfl⟩
      obtain ⟨y,hy,ey⟩ := ih.2.2 z hh
      exact ⟨y,List.mem_cons_of_mem _ hy,ey⟩

end GraphRegularity.TableRun
