import OnlineReachabilityPreservers.HalfFiveAcyclicRowOppositeCleaning
import Mathlib.Data.List.FinRange

/-! Ordered row systems for a cycle with a pendant path. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset SimpleGraph

/-- Descending unit rows arrive first, followed by the entire ascending
row and the closing comparison from the attachment vertex to zero. -/
def cycleTailRows {n : ℕ} (attachment : Fin (n+1)) (i : Fin (n+2)) :
    List (Fin (n+1)) :=
  if small : i.val < n then [⟨i.val+1, by omega⟩, ⟨i.val, by omega⟩]
  else if i.val = n then List.finRange (n+1)
  else [attachment, 0]

private theorem beforePair {V : Type*} [DecidableEq V] {a b x y : V} (different : a ≠ b) :
    BeforeIn (fun _ : Unit => [a,b]) () x y ↔ x = a ∧ y = b := by
  constructor
  · intro on
    rcases List.mem_cons.mp on.1 with rfl | hx
    · rcases List.mem_cons.mp on.2.1 with rfl | hy
      · exact (lt_irrefl _ on.2.2).elim
      · exact ⟨rfl, List.mem_singleton.mp hy⟩
    · obtain rfl := List.mem_singleton.mp hx
      rcases List.mem_cons.mp on.2.1 with rfl | hy
      · have impossible := on.2.2
        simp [different] at impossible
      · obtain rfl := List.mem_singleton.mp hy
        exact (lt_irrefl _ on.2.2).elim
  · rintro ⟨rfl, rfl⟩
    simp [BeforeIn, different, different.symm]

theorem cycleTailRows_before_iff {n : ℕ} {attachment : Fin (n+1)} (positive : 0 < attachment.val)
    (i : Fin (n+2)) (x y : Fin (n+1)) :
    BeforeIn (cycleTailRows attachment) i x y ↔
      (i.val < n ∧ x.val = i.val+1 ∧ y.val = i.val) ∨
      (i.val = n ∧ x.val < y.val) ∨ (i.val = n+1 ∧ x = attachment ∧ y = 0) := by
  by_cases small : i.val < n
  · let a : Fin (n+1) := ⟨i.val+1, by omega⟩
    let b : Fin (n+1) := ⟨i.val, by omega⟩
    have distinct : a ≠ b := by intro same; have h := congrArg Fin.val same; simp [a,b] at h
    have row : cycleTailRows attachment i = [a,b] := by simp [cycleTailRows, small, a, b]
    have step : BeforeIn (cycleTailRows attachment) i x y ↔ x = a ∧ y = b := by
      simpa only [BeforeIn, row] using beforePair (x := x) (y := y) distinct
    rw [step]
    simp only [small, show i.val ≠ n by omega, show i.val ≠ n+1 by omega,
      true_and, false_and, or_false, Fin.ext_iff]
    rfl
  · by_cases center : i.val = n
    · simp [BeforeIn, cycleTailRows, center]
    · have last : i.val = n+1 := by have := i.isLt; omega
      have distinct : attachment ≠ 0 := fun same => by
        rw [same] at positive
        exact (Nat.lt_irrefl 0) positive
      have row : cycleTailRows attachment i = [attachment,0] := by simp [cycleTailRows,small,center]
      have step : BeforeIn (cycleTailRows attachment) i x y ↔ x = attachment ∧ y = 0 := by
        simpa only [BeforeIn, row] using beforePair (x := x) (y := y) distinct
      rw [step]
      exact ⟨fun h => Or.inr (Or.inr ⟨last, h⟩), fun h =>
        h.elim (fun a => (small a.1).elim) (fun b => b.elim (fun a => (center a.1).elim) And.right)⟩

private theorem boundedDescendingChain {n k : ℕ} (v : Fin (k+1) → Fin (n+1))
    (step : ∀ j : Fin k, (v j.castSucc).val ≤ (v j.succ).val + 1) :
    (v 0).val ≤ (v (Fin.last k)).val + k := by
  have bound : ∀ j : Fin (k+1), (v 0).val ≤ (v j).val + j.val := by
    apply Fin.induction
    · simp
    · intro j ih
      have next := step j
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega
  exact bound (Fin.last k)

/-- The half-bridge cutoff reaches the numeric label of the attachment.
An early unit-row river has no earlier last row, the ascending river
has no rising arc, and the closing river cannot descend quickly enough. -/
theorem cycleTailRows_halfFree {n cutoff : ℕ} (attachment : Fin (n+1))
    (positive : 0 < attachment.val) (cap : cutoff ≤ attachment.val) :
    HalfBridgeFree (BeforeIn (cycleTailRows attachment)) cutoff := by
  intro k short b earlier
  have river := (cycleTailRows_before_iff positive _ _ _).mp b.riverStep
  have steps (j : Fin (k+1)) := (cycleTailRows_before_iff positive _ _ _).mp (b.arcStep j)
  have lastBefore : BeforeIn (cycleTailRows attachment) (b.arc (Fin.last k))
      (b.vertex (Fin.last k).castSucc) (b.vertex (Fin.last (k+1))) := by
    simpa only [Fin.succ_last] using b.arcStep (Fin.last k)
  have lastStep := (cycleTailRows_before_iff positive _ _ _).mp lastBefore
  change (b.arc (Fin.last k)).val < b.river.val at earlier
  rcases river with unit | center | closing
  · rcases lastStep with lastUnit | lastCenter | lastClosing
    · omega
    · omega
    · have := b.river.isLt
      omega
  · have descending (j : Fin (k+1)) :
        (b.vertex j.succ).val ≤ (b.vertex j.castSucc).val := by
      rcases steps j with arcUnit | arcCenter | arcClosing
      · omega
      · exact (b.river_ne_arc j (Fin.ext (center.1.trans arcCenter.1.symm))).elim
      · obtain ⟨_, hx, hy⟩ := arcClosing
        rw [hx, hy]
        exact Nat.zero_le _
    have bound : ∀ i : Fin (k+2), (b.vertex i).val ≤ (b.vertex 0).val := by
      apply Fin.induction
      · exact le_rfl
      · intro j ih
        exact (descending j).trans ih
    exact (not_lt_of_ge (bound (Fin.last (k+1)))) center.2
  · have gradual (j : Fin (k+1)) :
        (b.vertex j.castSucc).val ≤ (b.vertex j.succ).val + 1 := by
      rcases steps j with arcUnit | arcCenter | arcClosing
      · omega
      · exact arcCenter.2.le.trans (Nat.le_succ _)
      · exact (b.river_ne_arc j (Fin.ext (closing.1.trans arcClosing.1.symm))).elim
    have bound : (b.vertex 0).val ≤ (b.vertex (Fin.last (k+1))).val + (k+1) :=
      boundedDescendingChain b.vertex gradual
    obtain ⟨_, hx, hy⟩ := closing
    rw [hx, hy] at bound
    simp at bound
    omega

/-- The ascending row comes after each of the descending unit rows. -/
def cycleTailCenter (n : ℕ) : Fin (n+2) := ⟨n, by omega⟩

/-- The graph consists of the consecutive edges and a closing edge
joining the attachment to zero. -/
def cycleTailGraph {n : ℕ} (attachment : Fin (n+1)) (positive : 0 < attachment.val) :
    SimpleGraph (Fin (n+1)) where
  Adj x y :=
    x.val+1 = y.val ∨ y.val+1 = x.val ∨
      (x = 0 ∧ y = attachment) ∨ (y = 0 ∧ x = attachment)
  symm := ⟨by
    intro _ _ edge
    rcases edge with first | second | firstClose | secondClose
    · exact Or.inr (Or.inl first)
    · exact Or.inl second
    · exact Or.inr (Or.inr (Or.inr firstClose))
    · exact Or.inr (Or.inr (Or.inl secondClose))⟩
  loopless := ⟨by
    intro x edge
    rcases edge with first | second | firstClose | secondClose
    · omega
    · omega
    · have zero : attachment = 0 := firstClose.2.symm.trans firstClose.1
      rw [zero] at positive
      exact (Nat.lt_irrefl 0) positive
    · have zero : attachment = 0 := secondClose.2.symm.trans secondClose.1
      rw [zero] at positive
      exact (Nat.lt_irrefl 0) positive⟩

private theorem cycleTailCenter_before {n : ℕ} {attachment : Fin (n+1)} (positive : 0 < attachment.val)
    (x y : Fin (n+1)) :
    BeforeIn (cycleTailRows attachment) (cycleTailCenter n) x y ↔ x.val < y.val := by
  simpa [cycleTailCenter, show n ≠ n+1 by omega] using
    cycleTailRows_before_iff positive (cycleTailCenter n) x y

private theorem cycleTailRows_close_exists {n : ℕ} {attachment : Fin (n+1)}
    (positive : 0 < attachment.val) :
    BeforeIn (cycleTailRows attachment) (⟨n+1, by omega⟩ : Fin (n+2)) attachment 0 :=
  (cycleTailRows_before_iff positive _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- The opposite graph of the ascending row has exactly the consecutive
edges and the closing edge. -/
theorem cycleTailRows_center_graph {n : ℕ} (attachment : Fin (n+1)) (positive : 0 < attachment.val) :
    rowOppositeGraph (cycleTailRows attachment) (cycleTailCenter n) = cycleTailGraph attachment positive := by
  ext x y
  change (∃ i : Fin (n+2), (BeforeIn (cycleTailRows attachment) (cycleTailCenter n) x y ∧
      BeforeIn (cycleTailRows attachment) i y x) ∨
      (BeforeIn (cycleTailRows attachment) i x y ∧
        BeforeIn (cycleTailRows attachment) (cycleTailCenter n) y x)) ↔ _
  constructor
  · rintro ⟨i, forward | backward⟩
    · have rise := (cycleTailCenter_before positive x y).mp forward.1
      rcases (cycleTailRows_before_iff positive i y x).mp forward.2 with unit | center | closing
      · exact Or.inl (by omega)
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨closing.2.2, closing.2.1⟩))
    · have rise := (cycleTailCenter_before positive y x).mp backward.2
      rcases (cycleTailRows_before_iff positive i x y).mp backward.1 with unit | center | closing
      · exact Or.inr (Or.inl (by omega))
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨closing.2.2, closing.2.1⟩))
  · intro edge
    change x.val+1 = y.val ∨ y.val+1 = x.val ∨
      (x = 0 ∧ y = attachment) ∨ (y = 0 ∧ x = attachment) at edge
    rcases edge with unit | unit | close | close
    · have small : x.val < n := by have := y.isLt; omega
      exact ⟨⟨x.val, by omega⟩, Or.inl ⟨(cycleTailCenter_before positive x y).mpr (by omega),
        (cycleTailRows_before_iff positive _ _ _).mpr (Or.inl ⟨small, unit.symm, rfl⟩)⟩⟩
    · have small : y.val < n := by have := x.isLt; omega
      exact ⟨⟨y.val, by omega⟩, Or.inr ⟨
        (cycleTailRows_before_iff positive _ _ _).mpr (Or.inl ⟨small, unit.symm, rfl⟩),
        (cycleTailCenter_before positive y x).mpr (by omega)⟩⟩
    · rw [close.1, close.2]
      exact ⟨_, Or.inl ⟨(cycleTailCenter_before positive 0 attachment).mpr positive,
        cycleTailRows_close_exists positive⟩⟩
    · rw [close.1, close.2]
      exact ⟨_, Or.inr ⟨cycleTailRows_close_exists positive,
        (cycleTailCenter_before positive 0 attachment).mpr positive⟩⟩

/-- Every row is simple and nonempty. -/
theorem cycleTailRows_valid {n : ℕ} (attachment : Fin (n+1))
    (positive : 0 < attachment.val) (i : Fin (n+2)) :
    cycleTailRows attachment i ≠ [] ∧ (cycleTailRows attachment i).Nodup := by
  unfold cycleTailRows
  split
  · have different : (⟨i.val+1, by omega⟩ : Fin (n+1)) ≠ ⟨i.val, by omega⟩ := by
      intro same
      have eq := congrArg Fin.val same
      change i.val+1 = i.val at eq
      omega
    simp [different]
  · split
    · exact ⟨List.ne_nil_of_length_pos (by simp), List.nodup_finRange _⟩
    · have different : attachment ≠ 0 := by
        intro same
        rw [same] at positive
        exact (Nat.lt_irrefl 0) positive
      simp [different]

/-- A short row has at most one opposite neighbor at every label. -/
theorem cycleTailRows_noncentral_row_unique {n : ℕ} (attachment : Fin (n+1))
    (positive : 0 < attachment.val) (i : Fin (n+2)) (short : i ≠ cycleTailCenter n)
    {x y z : Fin (n+1)}
    (xy : (rowOppositeGraph (cycleTailRows attachment) i).Adj x y)
    (xz : (rowOppositeGraph (cycleTailRows attachment) i).Adj x z) : y = z := by
  have off : i.val ≠ n := fun eq => short (Fin.ext eq)
  have own {a b : Fin (n+1)} (edge : (rowOppositeGraph (cycleTailRows attachment) i).Adj a b) :
      BeforeIn (cycleTailRows attachment) i a b ∨ BeforeIn (cycleTailRows attachment) i b a := by
    obtain ⟨_, same | other⟩ := edge
    · exact Or.inl same.1
    · exact Or.inr other.2
  have direction {a b : Fin (n+1)} (step : BeforeIn (cycleTailRows attachment) i a b) :
      (i.val < n ∧ a.val = i.val+1 ∧ b.val = i.val) ∨
        (i.val = n+1 ∧ a = attachment ∧ b = 0) :=
    ((cycleTailRows_before_iff positive i a b).mp step).imp_right
      (fun h => h.resolve_left (fun center => off center.1))
  rcases own xy with first | first <;> rcases own xz with second | second
  all_goals
    apply Fin.ext
    rcases direction first with left | left <;> rcases direction second with right | right
    all_goals
      try simp only [Fin.ext_iff, Fin.val_zero] at left right
      omega

/-- The consecutive descending rows and the closing row form a half-bridge
one step above the exclusion cutoff. -/
theorem cycleTailRows_not_halfFree_successor {n : ℕ} (attachment : Fin (n+1))
    (positive : 0 < attachment.val) :
    ¬ HalfBridgeFree (BeforeIn (cycleTailRows attachment)) (attachment.val+1) := by
  have attachmentLt := attachment.isLt
  let k := attachment.val-1
  let vertex (j : Fin (k+2)) : Fin (n+1) := ⟨attachment.val-j.val, by omega⟩
  let arc (j : Fin (k+1)) : Fin (n+2) := ⟨attachment.val-j.val-1, by omega⟩
  let r : Fin (n+2) := ⟨n+1, by omega⟩
  have vertexInjective : Function.Injective vertex := by
    intro x y eq
    have eqVals := congrArg Fin.val eq
    apply Fin.ext
    change attachment.val-x.val = attachment.val-y.val at eqVals
    have xLt := x.isLt
    have yLt := y.isLt
    dsimp only [k] at xLt yLt
    omega
  have arcInjective : Function.Injective arc := by
    intro x y eq
    have eqVals := congrArg Fin.val eq
    apply Fin.ext
    change attachment.val-x.val-1 = attachment.val-y.val-1 at eqVals
    have xLt := x.isLt
    have yLt := y.isLt
    dsimp only [k] at xLt yLt
    omega
  have apart (j : Fin (k+1)) : r ≠ arc j := by
    intro eq
    have vals := congrArg Fin.val eq
    change n+1 = attachment.val-j.val-1 at vals
    omega
  have first : vertex 0 = attachment := Fin.ext (Nat.sub_zero _)
  have last : vertex (Fin.last (k+1)) = 0 := by
    apply Fin.ext
    change attachment.val-(k+1) = 0
    dsimp only [k]
    omega
  have river : BeforeIn (cycleTailRows attachment) r (vertex 0) (vertex (Fin.last (k+1))) := by
    rw [first, last]
    exact cycleTailRows_close_exists positive
  have steps (j : Fin (k+1)) :
      BeforeIn (cycleTailRows attachment) (arc j) (vertex j.castSucc) (vertex j.succ) := by
    have jLt := j.isLt
    dsimp only [k] at jLt
    apply (cycleTailRows_before_iff positive _ _ _).mpr
    left
    change attachment.val-j.val-1 < n ∧
      attachment.val-j.val = attachment.val-j.val-1+1 ∧
      attachment.val-(j.val+1) = attachment.val-j.val-1
    omega
  let bridge : Bridge (BeforeIn (cycleTailRows attachment)) k :=
    ⟨vertex, arc, r, vertexInjective, arcInjective, apart, river, steps⟩
  intro free
  apply free (show k+2 ≤ attachment.val+1 by dsimp only [k]; omega) bridge
  change attachment.val-k-1 < n+1
  omega

/-- Only the ascending row has length potentially different from two. -/
theorem cycleTailRows_length {n : ℕ} (attachment : Fin (n+1)) (i : Fin (n+2)) :
    (cycleTailRows attachment i).length = if i.val = n then n+1 else 2 := by
  by_cases small : i.val < n
  · have off : i.val ≠ n := by omega
    simp [cycleTailRows, small, off]
  · by_cases center : i.val = n <;> simp [cycleTailRows, small, center]

/-- The closing row is distinct from all descending unit rows when it closes an actual cycle. -/
theorem cycleTailRows_distinct {n : ℕ} (attachment : Fin (n+1))
    (nondegenerate : 2 ≤ attachment.val) : Function.Injective (cycleTailRows attachment) := by
  have attachmentLt := attachment.isLt
  intro i j same
  apply Fin.ext
  have lengths := congrArg List.length same
  rw [cycleTailRows_length, cycleTailRows_length] at lengths
  have iLt := i.isLt
  have jLt := j.isLt
  by_cases iCenter : i.val = n <;> by_cases jCenter : j.val = n
  · omega
  · simp [iCenter, jCenter] at lengths
    omega
  · simp [iCenter, jCenter] at lengths
    omega
  · unfold cycleTailRows at same
    by_cases iSmall : i.val < n <;> by_cases jSmall : j.val < n
    · simp only [iSmall, jSmall, dite_true, List.cons.injEq, Fin.ext_iff] at same
      omega
    · simp only [iSmall, jSmall, dite_true, dite_false, jCenter, ite_false,
        List.cons.injEq, Fin.ext_iff, Fin.val_zero] at same
      omega
    · simp only [iSmall, jSmall, dite_true, dite_false, iCenter, ite_false,
        List.cons.injEq, Fin.ext_iff, Fin.val_zero] at same
      omega
    · omega

/-- The input mass comprises one spanning row and `n+1` two-label rows. -/
theorem cycleTailRows_mass {n : ℕ} (attachment : Fin (n+1)) :
    ∑ i, (cycleTailRows attachment i).length = 3*(n+1) := by
  have short (i : Fin n) : (cycleTailRows attachment i.castSucc.castSucc).length = 2 := by
    simp [cycleTailRows, i.isLt]
  have center : (cycleTailRows attachment (Fin.last n).castSucc).length = n+1 := by
    simp [cycleTailRows]
  have last : (cycleTailRows attachment (Fin.last (n+1))).length = 2 := by
    simp [cycleTailRows, show ¬ n+1 < n by omega]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, center, last]
  simp only [short, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change n*2+(n+1)+2 = 3*(n+1)
  omega

end OnlineReachabilityPreservers.SourceAudit
