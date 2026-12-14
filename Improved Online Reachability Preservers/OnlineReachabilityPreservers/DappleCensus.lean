import OnlineReachabilityPreservers.DappleThin
import OnlineReachabilityPreservers.TangleExact

/-! For each exceptional return use the closing label and one
different-length walking label as the two required labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle
local notation "Before" => SourceAudit.BeforeIn
variable {n k : ℕ} {I T : Type*} [Fintype I]
  {rows : I → List (Fin n)} {d : I → ℕ}

theorem witness (t : returns d rows k) :
    ∃ l, t.val.1.1 ≠ l ∧ ∃ e ∈ t.val.2, e.1 = l := by
  classical
  obtain ⟨e,m,far⟩ := (mem_filter.mp t.property).2.2.2.2
  refine ⟨e.1,?_,e,m,rfl⟩
  intro h
  apply far
  rw [h]
  unfold Similar
  omega

theorem certifies (d : I → ℕ) (rows : I → List (Fin n)) (k : ℕ) :
    ∃ l : returns d rows k → I, (∀ t, t.val.1.1 ≠ l t) ∧
    Two rows k (Similar d) (fun t => t.val.2) (fun t => t.val.1.1) l (fun t => t.val.1.2.1) := by
  choose l diff appears using fun t : returns d rows k => witness t
  refine ⟨l,diff,?_⟩
  intro i a b es ab w h size
  by_cases good : ∀ e ∈ es, Similar d i e.1
  · exact .inl good
  push Not at good
  let t : returns d rows k := ⟨((i,a,b),es),recorded.mpr ⟨size,ab,w,h,good⟩⟩
  obtain ⟨e,m,eq⟩ := appears t
  exact .inr ⟨t,fun _ m => m,⟨(i,a,b),List.mem_cons_self,rfl,.inl rfl⟩,
    e,List.mem_cons_of_mem _ m,eq⟩

variable {F : T → List (Step I (Fin n))} {j l : T → I} {x : T → Fin n}

theorem strip_two (s : Fin 32) (ss : ∀ i, (rows i).Nodup) (pos : ∀ i, 0 < d i)
    (plan : Two rows k (Similar d) F j l x) :
    Two (strip d s rows) k (fun i r => top d s i = top d s r) F j l x := by
  intro i a b es ab w simple len
  obtain ⟨path,live⟩ := restore d s ss w
  rcases plan (listBefore_of_sublist (ss i) (part d s rows i) ab) path simple len with safe | guard
  · left
    intro e m
    obtain ⟨l,r⟩ := safe e m
    unfold top
    rw [agree (pos i) (pos e.1) (survive d s ab) (live e m) l r]
  exact .inr guard

end OnlineReachabilityPreservers.Dapple
