import VFTEmulators.FanShape
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ}
abbrev Coin (D : Type) := D × D × D × Option D
def legs {D : Type} [DecidableEq D] (q : Coin D) : Graph D :=
  match q.2.2.2 with
  | none => {s(q.1,q.2.2.1),s(q.2.2.1,q.2.1)}
  | some j => {s(q.1,q.2.2.1),s(q.2.2.1,j),s(j,q.2.1)}
def link {D : Type} (q : Coin D) := s(q.1,q.2.1)
def mix {D : Type} [DecidableEq D] (R : Finset (Coin D)) (S : Graph D) :=
  S ∪ (R.filter fun q => legs q ⊆ S).image link
variable (J : Net m) (R : Finset (Coin (N m p)))
def decision (e : Sym2 (N m p)) (S : Graph (N m p)) :=
  ∃ F, forces (input J p) (mix R S) (costW J) 3 5 (orientation e).1 (orientation e).2 F
def take : Sym2 (N m p) → Prop :=
  (measure (rank J)).wf.fix fun e recu =>
    e ∈ input J p ∧ decision J R e (univ.filter fun a =>
      if h : rank J a < rank J e then recu a h else False)

def span := univ.filter (take J R)
def prior (e : Sym2 (N m p)) := (span J R).filter fun a => rank J a < rank J e
def H (e : Sym2 (N m p)) := mix R (prior J R e)
def Force (i j : (N m p)) := forces (input J p) (H J R s(i,j)) (costW J) 3 5 i j

theorem prior_mem {a e : Sym2 (N m p)} : a ∈ prior J R e ↔ a ∈ span J R ∧ rank J a < rank J e :=
  mem_filter
theorem rule (e : Sym2 (N m p)) :
    e ∈ span J R ↔ e ∈ input J p ∧ decision J R e (prior J R e) := by
  rw [span,mem_filter,and_iff_right (mem_univ _),take,WellFounded.fix_eq]
  apply and_congr_right;intro _; apply iff_of_eq;apply congrArg (decision J R e)
  ext a
  simp [prior,span,take,ite_prop_iff_and,and_comm]; tauto
theorem rev {i j : (N m p)} {F : Finset (N m p)} (h : Force J R i j F) : Force J R j i F := by
  obtain ⟨size,hi,hj,lt⟩ := h
  refine ⟨size,hj,hi,?_⟩
  change _ < cost _ (H J R s(j,i)) (undirected (W J)) _ _ _
  rw [Sym2.eq_swap (a := j),cost_swap]
  rw [show costW J j i = costW J i j by unfold costW;rw [flip]]
  exact lt

theorem accept (i j : (N m p)) :
    s(i,j) ∈ span J R ↔ 0 < tag J i j ∧ ∃ F, Force J R i j F := by
  rw [rule,mem]
  have eq := orient_eq s(i,j)
  unfold decision
  rcases Sym2.eq_iff.mp eq with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g]
  · rfl
  apply and_congr_right
  intro _
  have back : ∀ F, forces (input J p) (mix R (prior J R s(i,j))) (costW J) 3 5 j i F ↔
      Force J R j i F := by intro F;unfold Force H;rw [Sym2.eq_swap (a := j)]
  simp_rw [back]
  exact exists_congr fun _ => ⟨rev J R,rev J R⟩

theorem old {i j : (N m p)} {e : Sym2 (N m p)} (h : s(i,j) ∈ prior J R e) :
    0 < tag J i j ∧ tag J i j ≤ block J e :=
  ⟨((accept J R i j).mp ((prior_mem J R).mp h).1).1,monotone J ((prior_mem J R).mp h).2.le⟩
theorem cheap (i j : (N m p)) (_ : Adj (input J p) i j) : 1 ≤ costW J i j := by
  unfold costW;split
  · have a : (17/16 : ℝ≥0∞) * 16 = 17 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
    by_contra! h
    have t := mul_le_mul' h.le (le_refl (16 : ℝ≥0∞))
    rw [a] at t;norm_num at t
  exact le_rfl
end
end VFTEmulators.Gadget
