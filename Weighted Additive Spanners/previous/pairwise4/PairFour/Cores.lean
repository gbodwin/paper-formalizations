import PairFour.Receipts
open Finset
namespace WA.Exec.Demand
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {H : Ed V} {rs : List (Proposal V)} {o : Accepted V}
local notation "n" => Fintype.card V

theorem batch_receipt (e : batch N P q H rs = some o) :
    o.selected = (rs.take o.used).filter (fun R => #(trial N P q R) ≤ 98*(6*n*q^2)) ∧
    ∀ f, f ∈ o.graph ↔ f ∈ H ∨ ∃ R ∈ o.selected, f ∈ trial N P q R := by
  induction rs generalizing H o with
  | nil => simp [batch] at e
  | cons R rs ih =>
    rw [batch] at e
    split at e
    · rename_i h
      cases e
      simp [next,h.1]
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp e
    subst o
    obtain ⟨sel,mem⟩ := ih ha
    by_cases le : #(trial N P q R) ≤ 98*(6*n*q^2)
    · simp [List.take_succ_cons,le,mem,next,sel,or_assoc]
    simp [List.take_succ_cons,le,mem,next,sel]

theorem phase_receipt (N : Network V) (P : Finset (V × V)) (bs : Batches V) (f : Sym2 V) :
    let o := phase N P bs
    f ∈ o.graph ↔ ∃ R ∈ o.selected, f ∈ trial N P (seventh #P) R := by
  unfold phase
  dsimp only
  split
  · simp [fallback]
  rename_i a h
  obtain ⟨_,_,_,_,_,e⟩ := first h
  simpa using (batch_receipt e).2 f

theorem Legal.trials {C : Tape V} {ss : List (Stage V)}
    (h : Legal N P C ss) (s : Stage V) (hs : s ∈ ss) :
    (∀ f, f ∈ s.result.graph ↔ ∃ R ∈ s.result.selected, f ∈ trial N s.pending (seventh #s.pending) R) ∧
    s.result.graph ⊆ join ss := by
  induction h with
  | done => simp at hs
  | @more P C a T rest pos eq _ _ _ _ ih =>
    rcases List.mem_cons.mp hs with rfl|m
    · subst a; exact ⟨phase_receipt _ _ _,subset_union_left⟩
    exact ⟨(ih m).1,(ih m).2.trans subset_union_right⟩

theorem Legal.purchases {C : Tape V} {ss : List (Stage V)}
    (h : Legal N P C ss) (s : Stage V) (hs : s ∈ ss)
    (R : Proposal V) (sel : R ∈ s.result.selected) :
    let q := seventh #s.pending
    let F := initial N (q^2)
    let L := n/q^4
    let log := Four.receipts N F L R.2
    (∀ u ∈ R.1, ∀ v, Reach N.real v u → Can N.real s.result.graph v u (dist N.real v u)) ∧
    (∀ p, (∃ r, (p,r) ∈ log) ↔ p ∈ R.2 ×ˢ R.2 ∧ ∃ a, Feasible N.real F p.1 p.2 L a) ∧
    ∀ p r, (p,r) ∈ log →
      Path N.real F p.1 p.2 (r.cost:ℝ) r.count r.edges r.nodes ∧
      #(r.edges \ F) = r.count ∧ r.count ≤ L ∧
      (∀ b, Feasible N.real F p.1 p.2 L b → (r.cost:ℝ) ≤ b) ∧
      r.edges ⊆ s.result.graph ∧ r.edges ⊆ join ss := by
  intro d F L log
  obtain ⟨eq,sub⟩ := h.trials s hs
  have ret : trial N s.pending d R ⊆ s.result.graph := fun f hf => (eq f).mpr ⟨R,sel,hf⟩
  refine ⟨fun u m v reach => ((Two.forest_spec N R.1).2.2 u m v reach).mono
    (subset_union_left.trans (subset_union_right.trans ret)),fun _ => Four.paid_iff,?_⟩
  intro p r e
  obtain ⟨mem,out⟩ := Four.receipt_iff.mp e
  obtain ⟨hx,hy⟩ := mem_product.mp mem
  obtain ⟨path,count,le,best⟩ := Four.optimal out
  have inc := (Four.keep hx hy out).trans ((union_subset_union (show F ⊆ base N s.pending d from subset_union_left) subset_union_right).trans ret)
  exact ⟨path,count,le,best,inc,inc.trans sub⟩

end WA.Exec.Demand
