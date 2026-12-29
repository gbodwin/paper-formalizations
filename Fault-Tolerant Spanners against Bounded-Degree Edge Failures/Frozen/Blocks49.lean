prelude
import Normalize48
namespace Blocks49
open JointCover LocalGraph Moving Fabric
variable {n m : Nat}
def whole (n : Nat) := graph (fun _ : E n => true)
def part (n m : Nat) := (vs n).take m
def color (m : Nat) (x : Fin n) := decide (x ∈ part n m)
def keep (m : Nat) (e : E n) := decide (color m e.1=color m e.2)
def cut (n m : Nat) := (whole n).filter (fun e => !(keep m e))
def left (n m : Nat) := graph (n:=n) (keep m)

theorem original (x : Fin n) : load id (whole n) x = n-1 := by
  rw [whole,valence,adj]
  have u : (row x).filter (unit x · (fun _ => true)) = row x := by
    apply List.filter_eq_self.mpr;intro _ _;rfl
  rw [u,row_len]

theorem exactCut : avoid (whole n) (cut n m) = left n m := by
  unfold avoid whole cut whole left graph
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases h : e.1.val < e.2.val <;> cases a : keep m e <;> simp [h,a]

theorem partLen (h : m≤n) : (part n m).length=m := by simp [part,Nat.min_eq_left h]
theorem ndPart : (part n m ++ (vs n).drop m).Nodup := by
  rw [part,List.take_append_drop];exact nd n

theorem price (h : m≤n) : (cut n m).length ≤ m*(n-1) := by
  let A := part n m
  have paid (e : E n) (he : e ∈ cut n m) : 1 ≤ mass A (fun x => incident id x e) := by
    have hm := (List.mem_filter.mp he).2
    by_cases z : e.1 ∈ A
    · exact Nat.le_trans (by simp [incident]) (summand z _)
    have t : e.2 ∈ A := by
      apply Classical.byContradiction;intro u
      simp [keep,color,show e.1 ∉ part n m from z,show e.2 ∉ part n m from u] at hm
    exact Nat.le_trans (by simp [incident]) (summand t _)
  rw [← Nat.mul_one (cut n m).length,← mconst]
  apply Nat.le_trans (mono paid)
  rw [swapMass]
  apply Nat.le_trans (mono (z:=fun _ => n-1) ?_)
  · rw [mconst,partLen h];exact Nat.le_refl _
  · intro x _
    rw [←original x]
    exact filter_mass _ _ _

theorem adj {x y : Fin n} : Coordinate.Adj (left n m) x y ↔ color m x=color m y ∧ x≠y := by
  unfold Coordinate.Adj left graph
  simp only [List.mem_filter,pair,true_and,Bool.and_eq_true,decide_eq_true_eq,keep]
  constructor
  · rintro (⟨a,e⟩|⟨a,e⟩)
    · exact ⟨e,fun t => Nat.ne_of_lt a (congrArg Fin.val t)⟩
    · exact ⟨e.symm,fun t => Nat.ne_of_lt a (congrArg Fin.val t.symm)⟩
  · rintro ⟨e,a⟩
    rcases Nat.lt_or_gt_of_ne (fun eq => a (Fin.ext eq)) with h|h
    · exact .inl ⟨h,e⟩
    · exact .inr ⟨h,e.symm⟩

theorem stable {x y : Fin n} {l : List (E n)} (t : Trail id x y l)
    (v : ∀ e ∈ l, ValidArc (Coordinate.Adj (left n m)) e) : color m x=color m y := by
  induction t with
  | stay => rfl
  | step e => exact (v e (by simp)).elim (congrArg (color m)) (fun a => (adj.mp a).1)
  | flip _ ih => exact (ih v).symm
  | join _ _ ih ij =>
    exact (ih (fun e a => v e (List.mem_append_left _ a))).trans
      (ij (fun e a => v e (List.mem_append_right _ a)))

theorem pool (h : m+m≤n) (x : Fin n) :
    ∃ Z : List (Fin n), Z.Nodup ∧ m ≤ Z.length ∧ ∀ z ∈ Z, color m z=color m x := by
  obtain ⟨a,b,c⟩ := List.nodup_append.mp (ndPart (m:=m) (n:=n))
  by_cases e : x ∈ part n m
  · exact ⟨part n m,a,Nat.le_of_eq (partLen (m:=m) (n:=n) (by omega)).symm,fun z hz => by simp [color,e,hz]⟩
  refine ⟨(vs n).drop m,b,by simp;omega,?_⟩
  intro z hz
  have k : z ∉ part n m := fun f => c z f z hz rfl
  simp [color,e,k]
end Blocks49
