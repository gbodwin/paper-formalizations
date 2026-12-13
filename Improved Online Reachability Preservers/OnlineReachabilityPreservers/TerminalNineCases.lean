import OnlineReachabilityPreservers.TerminalNineCleaning

/-! Sufficient hypotheses for the terminal test and the effect of
passing to a subfamily. All tests refer to the rows before copying. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Detour TerminalCut Comparison RowBand Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r : ℕ} {rows part : Family n p}

theorem sparse_of_missing (ok : ∀ ⦃i v⦄, v ∈ rows i → ∃ t, ¬ Event rows i v t) :
    Sparse rows 1 := by
  classical
  unfold Sparse
  rw [one_mul]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  have same : light rows i = rows i :=
    List.filter_eq_self.mpr fun _ h => decide_eq_true (ok h)
  rw [same]

theorem sparse_of_three (three : BridgeFree (Before rows) 3) : Sparse rows 1 := by
  refine sparse_of_missing (fun i v _ => ⟨.short,?_⟩)
  rintro ⟨R,a,len,nd,x,u,river,pref,step⟩
  obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
  simp only [List.mem_cons,not_or] at off
  obtain ⟨ne,away⟩ := off
  have clean : (a ++ [i]).Nodup :=
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨away,(List.nodup_cons.mp rest).2⟩)
  exact (pref.route.append (.single step)).forbidden clean
    (by simp [Ne.symm ne,(List.nodup_cons.mp rest).1]) river
    (by simp only [List.length_append,List.length_singleton]; omega) three

theorem sparse_of_no_cycle (cycle : NoCycle rows 3) : Sparse rows 1 := by
  refine sparse_of_missing (fun i v _ => ⟨.four,?_⟩)
  rintro ⟨_,y,b,step,back,nd,len⟩
  exact cycle step back.route (List.nodup_cons.mp nd).2 (List.nodup_cons.mp nd).1 (by omega)

/-- A constant fraction suffices even if this fraction is found only
after taking sublists. Distinct input rows may become identical
after the deletion. -/
theorem sublists (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9)
    (hn : 0 < n) (hp : 0 < p) (hr : 0 < r) (few : p^3 ≤ n^2)
    (pos : 0 < mass rows) (sub : ∀ i, (part i).Sublist (rows i))
    (big : mass rows ≤ r * mass part) (share : Sparse part r) :
    Clean n p 9 (mass rows) (r * TerminalNine.loss r) := by
  have ok := localOrderAdmissible_of_sublist (half := true) ss sub free
  obtain ⟨v,hv,l,hl,out,nd,allowed,lo,hi,caps⟩ := indexed
    (fun i => (sub i).nodup (ss i)) ok hn hp hr few (Nat.pos_of_mul_pos_left (pos.trans_le big)) share
  refine ⟨v,hv,l,hl,out,nd,allowed,?_,hi.trans (sum_le_sum fun i _ => (sub i).length_le),caps⟩
  rw [mul_assoc]
  exact big.trans (Nat.mul_le_mul_left _ lo)

end OnlineReachabilityPreservers.TerminalNine
