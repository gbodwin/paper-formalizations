import Directed.RouteSub
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

def extract (G : V → V → Prop) [DecidableRel G] (a b : V) :
    ℕ → (V × V → ℚ) → ℚ → List (Finset V)
  | 0,_,_ => []
  | k+1,f,R =>
    if 0 < R then
      let l := pick G a b f
      let S := links b l
      let t := cut f S R
      trim G a b l l.toFinset :: extract G a b k (debit f S t) (R-t)
    else []

def Enough (f : V × V → ℚ) (R : ℚ) (l : List (Finset V)) :=
  ∀ x : V → ℚ, (∀ j, 0 ≤ x j) → (∀ S ∈ l, 1 ≤ ∑ j ∈ S, x j) → R ≤ flux f (toll x)

omit [LinearOrder V] [DecidableRel G] in
theorem trivial_bound (h : Fund G U a b f R) (hr : R ≤ 0) (l : List (Finset V)) :
    Enough f R l :=
  fun _ hx _ => hr.trans (sum_nonneg (fun i _ => mul_nonneg (h.nn i) (hx i.1)))

theorem extracted (h : Fund G U a b f R) {k : ℕ} (hk : 0 < R → (arcs f).card < k) :
    let L := extract G a b k f R
    L.length ≤ k ∧ (∀ S ∈ L, S ∈ Poly.rowSet G U a b) ∧ Enough f R L := by
  induction k generalizing f R with
  | zero =>
    have e : R ≤ 0 := le_of_not_gt (fun q => (Nat.not_lt_zero _ (hk q)))
    exact ⟨le_rfl,by simp [extract],trivial_bound h e _⟩
  | succ k ih =>
    rw [extract]
    split
    case isFalse r => exact ⟨Nat.zero_le _,by simp,trivial_bound h (le_of_not_gt r) _⟩
    next r =>
      let l := pick G a b f
      let S := links b l
      let t := cut f S R
      let M := trim G a b l l.toFinset
      let tail := extract G a b k (debit f S t) (R-t)
      obtain ⟨nd,c,sub,pos,src⟩ := picked h r
      obtain ⟨sm,mem⟩ := label c sub
      obtain ⟨z,g,dec⟩ := reduce h r nd pos src
      have less : 0 < R-t → (arcs (debit f S t)).card < k := by
        intro lt
        rcases dec with eq|d
        · exact ((sub_pos.mp lt).ne eq.symm).elim
        exact d.trans_le (Nat.le_of_lt_succ (hk r))
      obtain ⟨sz,ok,paid⟩ := ih g less
      refine ⟨Nat.succ_le_succ sz,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨mem,ok⟩
      intro x hx p
      obtain ⟨m,v⟩ := List.forall_mem_cons.mp p
      have cost : 1 ≤ ∑ j ∈ l.toFinset, x j :=
        m.trans (sum_le_sum_of_subset_of_nonneg sm (fun i _ _ => hx i))
      have e : R-t ≤ flux (debit f (links b l) t) (toll x) := paid x hx v
      rw [linear,(total nd x x).1] at e
      have ge := mul_le_mul_of_nonneg_left cost (show 0 ≤ t from z.le)
      linarith only [ge,e]
end Directed.Routes
