import VFTEmulators.OnlineModel
namespace VFTEmulators.Online
open Finset Schedule
noncomputable section

inductive Node (m : ℕ) where
  | a | b | t | u | v | z | leaf (i : Fin m)
  deriving DecidableEq, Fintype

inductive Job (m : ℕ) where
  | root (i : Fin m) | stem | bridge | anchor | brace | trunk
  | twig (i : Fin m) | lastLeg | spoke (i : Fin m) | test
  deriving DecidableEq, Fintype

open Node Job
variable {m d : ℕ}
abbrev Tape (m d : ℕ) := Coins (Job m) (Node m) d

def ends : Job m → Node m × Node m
  | root i => (leaf i,a)
  | stem => (b,t)
  | bridge => (a,b)
  | anchor => (u,a)
  | brace => (b,u)
  | trunk => (z,u)
  | twig i => (leaf i,z)
  | lastLeg => (v,t)
  | spoke i => (leaf i,u)
  | test => (u,v)

def time : Job m → ℕ
  | root i => i.val
  | stem => m
  | bridge => m+1
  | anchor => m+2
  | brace => m+3
  | trunk => m+4
  | twig i => m+5+i.val
  | lastLeg => 2*m+5
  | spoke i => 2*m+6+i.val
  | test => 3*m+6

def plan (m : ℕ) : Schedule (Job m) (Node m) := ⟨ends,time⟩

def faults : Job m → Finset (Node m)
  | brace | twig _ => {a,t}
  | spoke _ => {a,z}
  | test => {a,b}
  | _ => ∅

def success (c : Tape m d) (i : Fin m) := (c (bridge,leaf i,t)).val = 0

def take (c : Tape m d) : Job m → Prop
  | spoke i => ¬ success c i
  | _ => True

def record (c : Tape m d) : Schedule.Trace (Job m) (Node m) := ⟨take c,faults⟩

abbrev priorEdges (c : Tape m d) := (plan m).sp (record c)
abbrev H (c : Tape m d) := (plan m).emulator (record c) c
abbrev G (m : ℕ) := (plan m).input

theorem node_count (m : ℕ) : Fintype.card (Node m) = m+6 := by
  rw [← Fintype.card_congr (Node.proxyTypeEquiv m)]
  simp
  omega

theorem well (m : ℕ) : (plan m).WellFormed := by
  refine ⟨?_,?_,?_⟩
  · intro i j eq
    cases i <;> cases j <;> simp [plan,time] at eq ⊢ <;> omega
  · intro i j eq
    cases i <;> cases j <;> simp [Schedule.label,plan,ends] at eq ⊢
    all_goals assumption
  intro i
  cases i <;> simp [plan,ends]

theorem input_mem (j : Job m) : (plan m).label j ∈ G m :=
  mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem prior_iff {c : Tape m d} {x y : Node m} {i : Job m} :
    s(x,y) ∈ priorEdges c i ↔
      ∃ j, take c j ∧ time j < time i ∧ (ends j = (x,y) ∨ ends j = (y,x)) := by
  rw [Schedule.sp_iff]
  apply exists_congr
  intro j
  simp [Schedule.label,plan,record,Prod.ext_iff]

theorem earlier (c : Tape m d) {j i : Job m} (tj : take c j) (lt : time j < time i) :
    (plan m).label j ∈ H c i :=
  mem_union_left _ (mem_image.mpr ⟨j,((plan m).past_iff (record c)).mpr ⟨tj,lt⟩,rfl⟩)

theorem bridge_before {c : Tape m d} {i : Job m} {j : Fin m} (lt : m+1 < time i)
    (hit : success c j) : s(leaf j,t) ∈ H c i := by
  classical
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨bridge,((plan m).past_iff (record c)).mpr ⟨trivial,lt⟩,?_⟩
  apply mem_image.mpr
  refine ⟨(leaf j,t),mem_filter.mpr ⟨mem_univ _,?_,hit⟩,rfl⟩
  have left : s(a,leaf j) ∈ priorEdges c bridge :=
    prior_iff.mpr ⟨root j,trivial,by simp [time]; omega,.inr rfl⟩
  have right : s(b,t) ∈ priorEdges c bridge :=
    prior_iff.mpr ⟨stem,trivial,by simp [time],.inl rfl⟩
  exact ⟨by simp,by simp [record,faults],by simp [record,faults],
    ⟨by simp [plan,ends],mem_insert_of_mem left⟩,⟨by simp [plan,ends],mem_insert_of_mem right⟩⟩

end
end VFTEmulators.Online
