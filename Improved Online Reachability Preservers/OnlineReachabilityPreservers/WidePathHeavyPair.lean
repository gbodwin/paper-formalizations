import OnlineReachabilityPreservers.WidePathHeavyComplete

/-! Two maxima, each with all four original-average bounds.
The max witnesses and the masses used in the caps may differ. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p v t k : ℕ}

def Clean (literal : Bool) (n p k M : ℕ) : Prop :=
  ∃ x ≤ n, ∃ y ≤ p, ∃ out : Rows x y, Valid k out ∧
    (literal = true → Distinct out) ∧ M ≤ 104*mass out ∧ mass out ≤ M ∧ frozenListCaps n p M out

def At (n p k : ℕ) : Prop :=
  ∀ literal : Bool, ∃ rows : Rows n p, Valid k rows ∧ (literal = true → Distinct rows) ∧
    (∀ other : Rows n p, Valid k other → (literal = true → Distinct other) →
      mass other ≤ mass rows) ∧ Clean literal n p k (mass rows)

theorem of_clip (four : 4 ≤ k) (hn : 0 < n) (hp : 0 < p) (literal : Bool)
    (rows : Rows n p) (valid : Valid k rows) (dist : literal = true → Distinct rows)
    (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (clip : 15*listLengthExcess rows (4*mass rows/p) ≤ 7*mass rows) :
    Clean literal n p k (mass rows) := by
  have good := regularization_list_frozen_of_small_length_excess (half:=false) (k:=k)
    rows valid.1 valid.2 (by simp) hn hp dense long clip
  cases literal
  · obtain ⟨x,hx,y,hy,out,ss,ok,a,b,c⟩ := good
    exact ⟨x,hx,y,hy,out,⟨ss,ok⟩,by simp,a,b,c⟩
  obtain ⟨inj,ne⟩ := dist rfl
  obtain ⟨x,hx,y,hy,out,di,no,nd,free,a,b,c⟩ :=
    regularization_list_frozen_distinct_of_indexed (half:=false) (k:=k) (retention:=104)
      rows inj ne valid.1 valid.2 (by omega) hn hp dense (by decide) (fun _ => good)
  exact ⟨x,hx,y,hy,out,⟨nd,free⟩,fun _ => ⟨di,no⟩,a,b,c⟩

theorem maximum (four : 4 ≤ k) (hv : 0 < v) (ht : 0 < t)
    (rows : Rows n p) (valid : Valid k rows) (vn : n ≤ v) (pt : p ≤ t)
    (room : 4*t ≤ (v-n)^2) (literal : Bool) :
    ∃ best : Rows v t, Valid k best ∧ (literal = true → Distinct best) ∧
      (∀ other : Rows v t, Valid k other → (literal = true → Distinct other) →
        mass other ≤ mass best) ∧ v ≤ mass best ∧ t ≤ mass best ∧ mass rows ≤ mass best := by
  obtain ⟨out,ok,dist,low⟩ := complete four rows valid vn pt room
  cases literal
  · obtain ⟨best,ss,free,top,d,h⟩ := localOrderExtremal_isDense v t k false hv ht
    exact ⟨best,⟨ss,free⟩,by simp,fun other w _ => top other w.1 w.2,d,h,
      low.trans (top out ok.1 ok.2)⟩
  obtain ⟨best,inj,nd,allowed,top,d,h⟩ := localOrderDistinctExtremal_isDense
    false (k:=k) ht ⟨out,dist.1,fun i => ⟨dist.2 i,ok.1 i⟩,ok.2⟩
  exact ⟨best,⟨fun i => (nd i).2,allowed⟩,fun _ => ⟨inj,fun i => (nd i).1⟩,
    fun other w g => top other (g rfl).1 (fun i => ⟨(g rfl).2 i,w.1 i⟩) w.2,d,h,
    low.trans (top out dist.1 (fun i => ⟨dist.2 i,ok.1 i⟩) ok.2)⟩

end OnlineReachabilityPreservers.Above
