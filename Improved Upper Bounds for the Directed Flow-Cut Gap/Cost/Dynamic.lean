import Directed.PathCost
namespace Directed.Serial
open Finset Program
variable {N : Type}

/-- Consume path cells until the shorter list ends. -/
def shorter : List N → List N → Bool × ℕ
  | [],_ => (true,1)
  | _::_,[] => (false,1)
  | _::u,_::v => let p := shorter u v; (p.1,p.2+1)

theorem shorter_spec (x y : List N) :
    ((shorter x y).1 = true ↔ x.length ≤ y.length) ∧ (shorter x y).2 ≤ y.length+1 := by
  induction x generalizing y with
  | nil => simp [shorter]
  | cons a x ih =>
    cases y with
    | nil => simp [shorter]
    | cons b y => simpa [shorter] using ih y

def prefer : List (List N) → Option (List N) × ℕ
 | [] => (none,0)
 | x::t =>
   let p := prefer t
   match p.1 with
   | none => (some x,p.2)
   | some y =>
      let z := shorter y x
      (if z.1 then some y else some x,p.2+z.2)

theorem prefer_eq (l : List (List N)) :
    (prefer l).1 = Program.least (fun _ => (1:ℚ)) l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [prefer,Program.least,← ih]
    cases (prefer t).1 with
    | none => rfl
    | some y => simp [len,(shorter_spec ..).1]

theorem prefer_fee (l : List (List N)) (k : ℕ) (h : ∀ x ∈ l, List.length x ≤ k) :
    (prefer l).2 ≤ l.length*(k+1) := by
  induction l with
  | nil => simp [prefer]
  | cons x t ih =>
    have v := ih (fun u a => h u (List.mem_cons_of_mem x a))
    have a (y) := shorter_spec y x
    have b := h x (List.mem_cons_self ..)
    rw [prefer,List.length_cons,Nat.succ_mul]
    cases (prefer t).1 with
    | none => exact v.trans (Nat.le_add_right ..)
    | some y => exact Nat.add_le_add v ((a y).2.trans (by omega))

variable [Fintype N] [LinearOrder N] (G : N → N → Prop) [DecidableRel G] (b : N)
def layer : ℕ → (N → Option (List N)) × ℕ
 | 0 => ((cache (univ.sort (· ≤ ·)) (direct G b)).read,Fintype.card N)
 | k+1 =>
    let p := layer k
    let t := (cache (univ.sort (· ≤ ·)) fun a => prefer (choices G univ b p.1 a)).read
    (fun a => (t a).1, p.2+∑ a, ((t a).2 + (Fintype.card N+1)))

theorem layer_eq (k : ℕ) : (layer G b k).1 = dp G univ (fun _ => (1:ℚ)) b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext a
    simp only [layer,cache_eq,prefer_eq,dp_step,ih]

def layerPrice (r : ℕ) := r*((r+1)*(r+1)+(r+1))
def pathPrice (r : ℕ) := r+r*layerPrice r

theorem layer_fee (k : ℕ) (h : k ≤ Fintype.card N) :
    let n := Fintype.card N
    (layer G b k).2 ≤ n+k*layerPrice n := by
  intro n
  induction k with
  | zero => simp [layer,n]
  | succ k ih =>
    have e := ih (by omega)
    simp only [layer,cache_eq,layer_eq,Nat.succ_mul k]
    rw [← Nat.add_assoc n]
    apply Nat.add_le_add e
    calc
      _ ≤ ∑ _ : N, ((n+1)*(n+1)+(n+1)) := by
        apply sum_le_sum
        intro a _
        obtain ⟨l,z⟩ := Directed.Cost.candidates G univ (fun _ => 1) a b k
        exact Nat.add_le_add ((prefer_fee _ (k+1) z).trans
          (Nat.mul_le_mul l (Nat.succ_le_succ h))) le_rfl
      _ = _ := by simp [layerPrice,n]

theorem path_fee : (layer G b (Fintype.card N)).2 ≤ pathPrice (Fintype.card N) :=
  layer_fee G b _ le_rfl
end Directed.Serial
