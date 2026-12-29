import Cost.Branch
namespace Directed.Serial
open Fair Online
variable {X : Type} {m : ℕ}
def readPanel : Tape → Panel X → ℕ × Result X
 | t,.leaf v => (0,some (v,t))
 | [],.split _ _ _ _ => (0,none)
 | h::t,.split a b l r =>
    let z := step a b l r h
    let p := readPanel t z.1
    (z.2+p.1,p.2)

theorem read_bound {c : Panel X} (h : bounded m c) (t : Tape) :
    (readPanel t c).2 = pull t (decode c) ∧
    (readPanel t c).1 ≤ (2*m+3)*Code.spent t (decode c) := by
  induction t generalizing c with
  | nil => cases c <;> simp [readPanel,decode,pull,Code.spent]
  | cons u t ih =>
    cases c with
    | leaf => simp [readPanel,decode,pull,Code.spent]
    | split a b l r =>
      obtain ⟨v,e,bnd⟩ := step_spec h u
      obtain ⟨x,y⟩ := ih v
      rw [e] at x y
      simp only [readPanel,decode,pull,Code.spent,Nat.mul_succ]
      exact ⟨x,(Nat.add_le_add bnd y).trans_eq (add_comm ..)⟩

def sampler (c : Panel X) : Runner X := fun t => readPanel t c

def demandPlan (d : X) : List X → Panel X
 | [] => .leaf d
 | x::t => if t.isEmpty then .leaf x else
    .split [()] (bars (t.length+1)) (.leaf x) (demandPlan d t)

theorem demand_plan (d : X) (l : List X) (h : l.length ≤ m) :
    bounded m (demandPlan d l) ∧
      decode (demandPlan d l) = (build (fun _ => 1) d l).2 := by
  induction l with
  | nil => exact ⟨trivial,rfl⟩
  | cons x t ih =>
    rw [List.length_cons] at h
    obtain ⟨u,v⟩ := ih (by omega)
    simp only [demandPlan,build,Maker.ones,List.isEmpty_iff,Nat.cast_eq_zero,
      List.length_eq_zero_iff]
    split
    · exact ⟨trivial,rfl⟩
    refine ⟨⟨by simp,by simp,by simpa using h,trivial,u⟩,?_⟩
    simp [decode,v,add_comm]

open Maker Adaptive Finset
variable {V : Type} [Fintype V] [LinearOrder V]
def pick (P : Finset (Pair V)) (live : P.Nonempty) : Panel ↥P :=
  demandPlan ((ordered P).head (by
    intro e
    have s := (sorted P).2.2
    rw [e,List.length_nil] at s
    exact (card_pos.mpr live).ne s)) (ordered P)

theorem pick_spec (P : Finset (Pair V)) (live : P.Nonempty) :
    bounded (Fintype.card V^2) (pick P live) ∧ decode (pick P live) = demand P live := by
  unfold pick demand
  exact demand_plan _ _ ((sorted P).2.2.trans_le (card_bound P))
end Directed.Serial
