import ReachabilityPreservers.OracleRow
namespace ReachabilityPreservers.MDGC.Sep
open FM Run Finset
variable {V : Type*} [LinearOrder V]

def slack (a : Answer V) (x : Rates) := value x a.form - 1

omit [LinearOrder V] in
theorem affine (a : Answer V) : Aff (slack a) := by
  apply Aff.sub _ (const _)
  generalize a.form = s
  induction s with
  | nil => exact const 0
  | cons c s ih =>
    simp only [value,List.map_cons,List.sum_cons]
    apply Aff.plus _ ih
    cases c
    · exact const 1
    exact coord _

theorem dominates (t : Tree V) (Q : Graph V) (b : CutPlan V) (y : Rates) :
    funds (fill y [] t) Q - 1 ≤ cutRow t Q b y :=
  sub_le_sub (sum_le_sum (fun p _ => branch_ge (fill y [] t) p (b p))) le_rfl

variable [Fintype V]

theorem separates (t : Tree V) (Q : Graph V) (x : Rates) :
    let a := oracle t Q x
    Aff (slack a) ∧ slack a x = funds (fill x [] t) Q - 1 ∧
    (∀ b, slack a x ≤ cutRow t Q b x) ∧
    (∀ y, 1 ≤ funds (fill y [] t) Q → 0 ≤ slack a y) ∧
    (0 ≤ slack a x ↔ ∀ b ∈ choices t (Network.edges Q), 0 ≤ cutRow t Q b x) := by
  intro a
  obtain ⟨_,_,m,h,f⟩ := spec t Q x
  have u : slack a x = funds (fill x [] t) Q - 1 := congrArg (· - 1) h
  refine ⟨affine a,u,fun b => u.le.trans (dominates _ _ _ _),?_,?_⟩
  · intro y n
    exact ((sub_nonneg.mpr n).trans (dominates t Q a.plan y)).trans (f y).ge
  exact ⟨fun l b _ => (l.trans u.le).trans (dominates _ _ _ _),
    fun p => (p _ m).trans (f x).ge⟩

/-- Only the selected labels enter the relaxed LP. -/
def restricted (t : Tree V) (Q : Graph V) (s : List (CutPlan V)) :
    Problem Addr (CutPlan V) :=
  ⟨slots [] t,boundsList [] (fun _ => 1) t,s,cutRow t Q,fun x => bill (fill x [] t)⟩

theorem ready {t : Tree V} {Q : Graph V} (yes : ∃ u, Feasible t u Q)
    {s : List (CutPlan V)} (sub : s ⊆ choices t (Network.edges Q)) : (restricted t Q s).Ready := by
  have h := tree_ready yes
  obtain ⟨y,a,w⟩ := h.yes
  exact ⟨h.dom,fun b m => h.lab b (sub m),h.cost,⟨y,a,fun b m => w b (sub m)⟩,h.nn⟩

theorem cut_check {t : Tree V} {Q : Graph V} {s : List (CutPlan V)}
    (fixed : shape t = t) (p : (restricted t Q s).Ready)
    (ok : 1 ≤ value (restricted t Q s).solve.x (oracle t Q (restricted t Q s).solve.x).form) :
    let a := (restricted t Q s).solve
    treeCheck t (fill a.x [] t) Q (combinePrices t a.z) = true := by
  let P := restricted t Q s
  let x := P.solve.x
  let z := combinePrices t P.solve.z
  obtain ⟨⟨a,_⟩,h,_,d⟩ := Problem.solved p
  have feasible : Feasible t (fill x [] t) Q :=
    ⟨(fill_shape _ _ _).trans fixed,(boundsList_iff t [] (fun _ => 1) x).mp a,
      ok.trans (spec t Q x).2.2.2.1.le⟩
  have pos : 0 ≤ z.reward := h.nn fun _ _ => zero_le_one
  change treeCheck t (fill x [] t) Q z = true
  rw [treeCheck,Bool.and_eq_true,treePrimal_iff,decide_eq_true_eq]
  refine ⟨feasible,pos,le_antisymm ?_ (dual_bound pos feasible)⟩
  obtain ⟨y,r,ny,tight⟩ := attain z Q t [] z.initial zero_le_one
  obtain ⟨Y,uY⟩ := realized (r.trans fixed)
  have b : P.domOK Y := (boundsList_iff t [] (fun _ => 1) Y).mpr (by rw [uY]; exact ny)
  have k := d Y b
  change bill (fill x [] t) + P.solve.z (fun a => cutRow t Q a Y) ≤ bill (fill Y [] t) at k
  have e : P.solve.z (fun a => cutRow t Q a Y) = estimate z Q [] z.initial 1 (fill Y [] t)
      - z.reward := collected h t Q Y
  rw [e,uY,tight,mul_one] at k
  rw [Prices.amount]
  linarith
end ReachabilityPreservers.MDGC.Sep
