import VFTEmulators.FloodRoom
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
variable (R : Finset (Coin (Node c)))
def decision (e : Sym2 (V)) (S : Graph (V)) :=
  ∃ F, forces (input c) (mix R S) (@costW c) ff 5 (orientation e).1 (orientation e).2 F
def take : Sym2 (V) → Prop :=
  (measure (@rank c)).wf.fix fun e recu =>
    e ∈ input c ∧ decision R e (univ.filter fun a =>
      if h : rank a < rank e then recu a h else False)

def span := univ.filter (take R)
def prior (e : Sym2 (V)) := (span R).filter fun a => rank a < rank e
def H (e : Sym2 (V)) := mix R (prior R e)
def Force (i j : (V)) := forces (input c) (H R s(i,j)) (@costW c) ff 5 i j

theorem prior_mem {a e : Sym2 (V)} : a ∈ prior R e ↔ a ∈ span R ∧ rank a < rank e :=
  mem_filter
theorem rule (e : Sym2 (V)) :
    e ∈ span R ↔ e ∈ input c ∧ decision R e (prior R e) := by
  rw [span,mem_filter,and_iff_right (mem_univ _),take,WellFounded.fix_eq]
  apply and_congr_right;intro _; apply iff_of_eq;apply congrArg (decision R e)
  ext a
  simp [prior,span,take,ite_prop_iff_and,and_comm]; tauto
theorem rev {i j : (V)} {F : Finset (V)} (h : Force R i j F) : Force R j i F := by
  obtain ⟨size,hi,hj,lt⟩ := h
  refine ⟨size,hj,hi,?_⟩
  change _ < cost _ (H R s(j,i)) (undirected (@W c)) _ _ _
  rw [Sym2.eq_swap (a := j),cost_swap]
  rw [show costW j i = costW i j by unfold costW;rw [flip]]
  exact lt

theorem accept (i j : (V)) :
    s(i,j) ∈ span R ↔ 0 < tag i j ∧ ∃ F, Force R i j F := by
  rw [rule,mem]
  have eq := orient_eq s(i,j)
  unfold decision
  rcases Sym2.eq_iff.mp eq with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g]
  · rfl
  apply and_congr_right
  intro _
  have back : ∀ F, forces (input c) (mix R (prior R s(i,j))) (@costW c) ff 5 j i F ↔
      Force R j i F := by intro F;unfold Force H;rw [Sym2.eq_swap (a := j)]
  simp_rw [back]
  exact exists_congr fun _ => ⟨rev R,rev R⟩

theorem old {i j : (V)} {e : Sym2 (V)} (h : s(i,j) ∈ prior R e) :
    0 < tag i j ∧ tag i j ≤ block e :=
  ⟨((accept R i j).mp ((prior_mem R).mp h).1).1,monotone ((prior_mem R).mp h).2.le⟩

end
end VFTEmulators.Overflow
