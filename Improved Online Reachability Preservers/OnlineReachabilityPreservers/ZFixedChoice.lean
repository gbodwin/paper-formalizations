import OnlineReachabilityPreservers.ZFixedVolume
import OnlineReachabilityPreservers.CascadeLattice

/-! A dichotomy for an arbitrary marked set, at a prescribed width.
The quiet alternative retains whole active paths for testing routes.
There is no unique-intersection hypothesis in this counting step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Detour Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W r k M C : ℕ} {rows : Family n p} {S U T : Fin p → Finset (Fin n)}

theorem replace (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (budget : 2*r+6 ≤ k) (pos : 0 < r) (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex rows W) ≤ 3*p)
    (sub : ∀ i, T i ⊆ U i) (incl : ∀ i, U i ⊆ (rows i).toFinset)
    (first : Stock rows W r S U) (second : Stock rows W r U T)
    (cap : mass rows ≤ M) (pm : 0 < M) (share : M ≤ C * ∑ i, (T i).card) :
    Cascade.Output n p k M (C * 4096 * (1152*523)) := by
  let selected (i) := (rows i).filter fun x => decide (x ∈ T i)
  have part (i) : (selected i).Sublist (rows i) := List.filter_sublist
  have simple (i) := (part i).nodup (ss i)
  have mem (i x) : x ∈ selected i ↔ x ∈ T i := by
    simp only [selected,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨List.mem_toFinset.mp (incl i (sub i m)),m⟩⟩
  have total : mass selected = ∑ i, (T i).card := by
    refine sum_congr rfl fun i _ => ?_
    have eq : (selected i).toFinset = T i := by ext x; rw [List.mem_toFinset,mem]
    exact (List.toFinset_card_of_nodup (simple i)).symm.trans (congrArg card eq)
  have selectFree : HalfBridgeFree (Before selected) k :=
    localOrderAdmissible_of_sublist (half := true) ss part free
  obtain ⟨kept,inside,keep,safe⟩ := eliminate_half_cycles selected simple (by decide : 0 < 2)
    (fun _ le => selectFree (le.trans (by omega)))
  have nd (i) := (inside i).nodup (simple i)
  have lift (i) := (inside i).trans (part i)
  have legal : HalfBridgeFree (Before kept) k :=
    localOrderAdmissible_of_sublist (half := true) ss lift free
  have base : OrderedExpansion.Base rows kept k :=
    ⟨fun i _ _ e => listBefore_of_sublist (ss i) (lift i) e,
      TerminalCut.unique_of_noCycle safe (by decide) legal (by omega),safe,free⟩
  have lower : M ≤ C * 4096 * mass kept := by
    rw [mul_assoc]
    rw [← total] at share
    exact share.trans (Nat.mul_le_mul_left C keep)
  have upper : mass kept ≤ M := le_trans (b := mass rows)
    (sum_le_sum fun i _ => (lift i).length_le) cap
  have pa := Nat.pos_of_mul_pos_left (pm.trans_le lower)
  have low := volume ss nd base budget hn hp slots
    (fun i v m => (mem i v).mp ((inside i).subset m)) sub incl first second
  exact (Cascade.lattice hn hp pa low).lift upper lower

def price (r : ℕ) := cost r * cost r

theorem choice (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (budget : 2*r+6 ≤ k) (pos : 0 < r) (hn : 0 < n) (hp : 0 < p)
    (slots : Fintype.card (ListBlockIndex rows W) ≤ 3*p)
    (incl : ∀ i, S i ⊆ (rows i).toFinset) (cap : mass rows ≤ M)
    (pm : 0 < M) (share : M ≤ C * ∑ i, (S i).card) :
    Cascade.Output n p k M (C * price r * 4096 * (1152*523)) ∨
      ∃ T, (∀ i, T i ⊆ S i) ∧ M ≤ C * price r * ∑ i, (T i).card ∧ Quiet rows W r T := by
  obtain ⟨A,sub,pay,alt⟩ := split rows W pos S
  have first : M ≤ C * cost r * ∑ i, (A i).card := by
    rw [mul_assoc]
    exact share.trans (Nat.mul_le_mul_left _ pay)
  rcases alt with done|one
  · have low : 0 < cost r := by unfold cost; positivity
    exact .inr ⟨A,sub,first.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ low))),done⟩
  obtain ⟨B,part,next,other⟩ := split rows W pos A
  have both : M ≤ C * price r * ∑ i, (B i).card := by
    rw [price,← mul_assoc, mul_assoc (C * cost r)]
    exact first.trans (Nat.mul_le_mul_left _ next)
  rcases other with done|two
  · exact .inr ⟨B,fun i => (part i).trans (sub i),both,done⟩
  exact .inl (replace ss free budget pos hn hp slots part
    (fun i => (sub i).trans (incl i)) one two cap pm both)

end OnlineReachabilityPreservers.FixedReturn
