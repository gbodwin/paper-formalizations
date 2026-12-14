import OnlineReachabilityPreservers.ShoreIndex

/-! Within one block, look for a sequence of jumps in the outgoing
index, or drops in the incoming index. The two lengths are separate. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W q : ℕ} {src rows : Family n p}

def Run {V : Type*} (E : V → V → Prop) : ℕ → V → Prop
  | 0, _ => True
  | d+1, x => ∃ y, E x y ∧ Run E d y

theorem rank {V : Type*} (E : V → V → Prop) (hq : 0 < q) :
    ∃ f : V → Fin q, ∀ x y, ¬ Run E q x → ¬ Run E q y → E x y → f x ≠ f y := by
  classical
  have choice (x : V) : ∃ j : Fin q, ¬ Run E q x →
      Run E j.val x ∧ ¬Run E (j.val+1) x := by
    by_cases h : Run E q x
    · exact ⟨⟨0,hq⟩,fun no => (no h).elim⟩
    have some : ∃ t, ¬ Run E t x := ⟨q,h⟩
    let d := Nat.find some
    have no : ¬ Run E d x := Nat.find_spec some
    have small : d ≤ q := Nat.find_min' some h
    have pos : 0 < d := Nat.pos_of_ne_zero (fun e => no (e.symm ▸ (show Run E 0 x from trivial)))
    refine ⟨⟨d-1,by omega⟩,fun _ => ⟨?_,?_⟩⟩
    · exact not_not.mp (Nat.find_min some (show d-1 < d by omega))
    simpa only [Nat.sub_add_cancel pos] using no
  choose f spec using choice
  refine ⟨f,fun x y a b e eq => (spec x a).2 ?_⟩
  rw [eq]
  exact ⟨y,e,(spec y b).1⟩

def Shift (src : Family n p) (W : ℕ) (i : Fin p) (rev : Bool) (x y : Fin n) :=
  Before src i x y ∧ block src W i x = block src W i y ∧
    Moves src W i x ∧ Moves src W i y ∧
    if rev then (right src W i y).val+2 ≤ (right src W i x).val
    else (left src W i x).val+2 ≤ (left src W i y).val

def Short (src : Family n p) (W q : ℕ) (i : Fin p) (x : Fin n) :=
  ¬ Run (Shift src W i false) q x ∧ ¬ Run (Shift src W i true) q x

noncomputable def ends (src : Family n p) (W : ℕ) : Keys n p :=
  fun i x => {left src W i x,right src W i x}

theorem short_cover (ss : ∀ i, (src i).Nodup) (hq : 0 < q)
    (part : ∀ i, (rows i).Sublist (src i))
    (good : ∀ i, ∀ x ∈ rows i, Moves src W i x ∧ Short src W q i x) :
    ∃ out, (∀ i, (out i).Sublist (rows i)) ∧ mass rows ≤ (q*q)*mass out ∧
      Cover src out W (left src W) (right src W) (ends src W) := by
  choose f a using fun i => rank (Shift src W i false) hq
  choose g b using fun i => rank (Shift src W i true) hq
  let C := Fin q × Fin q
  let color (i x) : C := (f i x,g i x)
  let A (d : C) (i) := (rows i).filter fun x => decide (color i x = d)
  have sub (d i) : (A d i).Sublist (rows i) := List.filter_sublist
  have per (i) : (rows i).length = ∑ d : C, (A d i).length := by
    have nd := (part i).nodup (ss i)
    rw [← List.toFinset_card_of_nodup nd,card_eq_sum_card_fiberwise (f := color i)
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun d _ => ?_
    rw [← List.toFinset_card_of_nodup ((sub d i).nodup nd)]
    congr 1
    ext x
    simp [A]
  have total : mass rows = ∑ d, mass (A d) := by
    unfold mass
    rw [sum_comm (s := (univ : Finset C))]
    exact sum_congr rfl fun i _ => per i
  obtain ⟨d,_,top⟩ := exists_max_image univ (fun d => mass (A d))
    (show (univ : Finset C).Nonempty from ⟨(⟨0,hq⟩,⟨0,hq⟩),mem_univ _⟩)
  refine ⟨A d,sub d,?_,?_⟩
  · rw [total]
    simpa only [sum_const,card_univ,C,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (g := fun _ => mass (A d)) top
  intro i x y e eq k range
  obtain ⟨mx,lx,rx⟩ := good i x ((sub d i).subset e.1)
  obtain ⟨my,ly,ry⟩ := good i y ((sub d i).subset e.2.1)
  have same {u} (on : u ∈ A d i) : color i u = d := of_decide_eq_true (List.mem_filter.mp on).2
  have id := (same e.1).trans (same e.2.1).symm
  have xy := listBefore_of_sublist (ss i) ((sub d i).trans (part i)) e
  simp only [ends,mem_insert,mem_singleton]
  rcases range with h|h
  · have no : ¬ (left src W i x).val+2 ≤ (left src W i y).val :=
      fun high => a i x y lx ly ⟨xy,eq,mx,my,high⟩ (congrArg Prod.fst id)
    omega
  have no : ¬ (right src W i y).val+2 ≤ (right src W i x).val :=
    fun high => b i x y rx ry ⟨xy,eq,mx,my,high⟩ (congrArg Prod.snd id)
  omega

end OnlineReachabilityPreservers.Shore
