import OnlineReachabilityPreservers.TerracePartition

/-! Assign a path of positive length d the number of width-L pieces
it needs. An empty path costs one slot. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

def label (rows : Fin p → List (Fin n)) (i : Fin p) :=
  ((rows i).length-1)/(4*mass rows/p)+1

theorem cover (hp : 0 < p) (long : p ≤ mass rows) (i : Fin p) :
    (rows i).length ≤ label rows i*(4*mass rows/p) := by
  have pos := (four_average_width hp long).1
  have step := Nat.lt_mul_div_succ ((rows i).length-1) pos
  rw [label,mul_comm]
  omega

theorem lower (rows : Fin p → List (Fin n)) (c : ℕ) :
    (fiber (label rows) c).card*(c-1)*(4*mass rows/p) ≤
      ∑ i ∈ fiber (label rows) c, (rows i).length := by
  have count : (fiber (label rows) c).card*(c-1)*(4*mass rows/p) =
      ∑ _ ∈ fiber (label rows) c, (c-1)*(4*mass rows/p) := by simp [mul_assoc]
  rw [count]
  apply sum_le_sum
  intro i hi
  rw [← (mem_filter.mp hi).2,label,Nat.add_sub_cancel]
  exact (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)

theorem from_cut (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (high : 8*max n p < mass rows)
    (cut : Fin p → List (Fin n)) (sub : ∀ i, (cut i).Sublist (rows i))
    (budget : 48*mass rows*loadSum cut (label rows) + 55*mass rows*n < 152*n*mass cut) :
    Result n p k (mass rows) := by
  apply combine ss free hn hp high (label rows) id _ (fun c _ => lower rows c)
    (cover hp (by omega)) cut sub budget
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  simp [label]

def Fits (rows : Fin p → List (Fin n)) : Prop :=
  ∃ cut, (∀ i, (cut i).Sublist (rows i)) ∧
    48*mass rows*loadSum cut (label rows) + 55*mass rows*n < 152*n*mass cut

theorem indexed (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (fit : 8*max n p < mass rows → Fits rows) : Result n p k (mass rows) := by
  rcases le_or_gt (mass rows) (8*max n p) with h|h
  · obtain ⟨v,hv,t,ht,out,nd,ok,lo,up,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree two hn hp dense long h
    exact ⟨v,hv,t,ht,out,nd,ok,lo.trans (Nat.mul_le_mul_right _ (by decide)),up,caps⟩
  obtain ⟨cut,sub,budget⟩ := fit h
  exact from_cut ss free hn hp h cut sub budget

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (fit : 8*max n p < mass rows → Fits rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn out) k ∧
      mass rows ≤ 1024*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed (half := false) rows distinct ne ss free two hn hp dense
    (by decide) (fun long => indexed ss free two hn hp dense long fit)

end OnlineReachabilityPreservers.Terrace
