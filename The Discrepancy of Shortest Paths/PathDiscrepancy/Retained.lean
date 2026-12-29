import PathDiscrepancy.Cover
/-! Approved correction of Proposition 5.8, v4 pp. 20–21 and 24–25.
A virtual pair never consumes a color. Edge labels use the order of each
block, while test paths may contain the edge in either orientation. -/
namespace PathDiscrepancy
open Finset
variable {V : Type*}

def pairs : List V → List (V × V)
  | x :: y :: t => (x,y) :: pairs (y :: t)
  | _ => []

theorem pair_mem (e : V × V) (b : List V) : e ∈ pairs b ↔ [e.1,e.2] <:+: b := by
  obtain ⟨u,v⟩ := e
  induction b with
  | nil => simp [pairs]
  | cons x s ih =>
    cases s with
    | nil => simp [pairs, List.infix_cons_iff]
    | cons y t =>
      rw [pairs, List.mem_cons, List.infix_cons_iff, ih]
      simp [Prod.mk.injEq]

theorem pairs_nodup {b : List V} (hb : b.Nodup) : (pairs b).Nodup := by
  induction b with
  | nil => simp [pairs]
  | cons x s ih =>
    cases s with
    | nil => simp [pairs]
    | cons y t =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hb
      rw [pairs, List.nodup_cons]
      exact ⟨fun h => hx ((pair_mem _ _ |>.mp h).subset (by simp)), ih ht⟩

theorem pairs_infix {a b : List V} (h : a <:+: b) : pairs a <:+: pairs b := by
  obtain ⟨l,r,rfl⟩ := h
  induction l with
  | nil =>
    simp only [List.nil_append]
    suffices pairs a <+: pairs (a ++ r) from this.isInfix
    induction a with
    | nil => simp [pairs]
    | cons x s ih =>
      cases s with
      | nil => simp [pairs]
      | cons y t => simpa only [List.cons_append, pairs, List.cons_prefix_cons, true_and] using
          (show (x,y) :: pairs (y :: t) <+: (x,y) :: pairs ((y::t) ++ r) from
            List.cons_prefix_cons.mpr ⟨rfl,ih⟩)
  | cons x l ih =>
    rw [List.cons_append, List.cons_append]
    generalize l ++ a ++ r = t at *
    cases t with
    | nil => exact ih
    | cons y t => rw [pairs]; exact List.infix_cons ih

variable [DecidableEq V]

def uses (q : List V) (e : V × V) : Bool :=
  decide (e ∈ pairs q ∨ e.swap ∈ pairs q)

/-- Edge consequence of undirected consistency. A path through both ends
of an edge used by another row traverses that edge in some orientation. -/
def edgeConsistency (P : Finset (List V)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ e, uses p e → e.1 ∈ q → e.2 ∈ q → uses q e

/-- Undirected Definition 3.1 in common-order form. -/
def Undirected (P : Finset (List V)) : Prop :=
  Contiguous P ∧ ∀ p ∈ P, ∀ q ∈ P,
    retain q.toFinset p = retain p.toFinset q ∨
    retain q.toFinset p = (retain p.toFinset q).reverse

theorem Undirected.edge {P : Finset (List V)} (h : Undirected P) : edgeConsistency P := by
  intro p hp q hq e huse hu hv
  have step (f : V × V) (hf : f ∈ pairs p) (hx : f.1 ∈ q) (hy : f.2 ∈ q) : uses q f := by
    have mem := retain_infix q.toFinset ((pair_mem _ _).mp hf)
    have seg : [f.1,f.2] <:+: retain q.toFinset p := by simpa [retain,hx,hy] using mem
    have sub := h.1.segment q hq p hp
    apply decide_eq_true
    rcases h.2 p hp q hq with eq|eq <;> rw [eq] at seg
    · exact Or.inl ((pair_mem _ _).mpr (seg.trans sub))
    · have rev : [f.2,f.1] <:+: retain p.toFinset q := by simpa using seg.reverse
      exact Or.inr ((pair_mem _ _).mpr (rev.trans sub))
  rcases of_decide_eq_true huse with hf|hf
  · exact step e hf hu hv
  · simpa only [uses, Prod.swap_swap, or_comm] using step e.swap hf hv hu

theorem uses_ends {e : V × V} {q : List V} (h : uses q e) :
    e.1 ∈ q ∧ e.2 ∈ q := by
  rcases of_decide_eq_true h with h|h
  · have hh := (pair_mem _ _).mp h
    exact ⟨hh.subset (by simp), hh.subset (by simp)⟩
  · have hh := (pair_mem _ _).mp h
    exact ⟨hh.subset (by simp), hh.subset (by simp)⟩

/-- The real edges retained in the block form an ordered list.
Testing membership in q picks out an interval even when b skips vertices. -/
theorem retained_interval {P : Finset (List V)} (consistent : edgeConsistency P)
    (R : Finset (V × V)) (real : ∀ e ∈ R, ∃ p ∈ P, uses p e)
    (b q : List V) (nd : b.Nodup) (hq : q ∈ P)
    (segment : retain q.toFinset b <:+: b) :
    (retain R (pairs b)).filter (uses q) <:+: retain R (pairs b) := by
  let t := retain q.toFinset b
  let a := retain R (pairs t)
  let z := (retain R (pairs b)).filter (uses q)
  have sub : a <:+: retain R (pairs b) := retain_infix R (pairs_infix segment)
  have yes : a.filter (uses q) = a := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨pair, hr⟩ := List.mem_filter.mp he
    obtain ⟨p, hp, used⟩ := real e (of_decide_eq_true hr)
    obtain ⟨hu,hv⟩ := uses_ends (q := t) (e := e) (by simp [uses, pair])
    exact consistent p hp q hq e used (by simpa [t,retain] using
      (of_decide_eq_true (List.mem_filter.mp hu).2)) (by simpa [t,retain] using
      (of_decide_eq_true (List.mem_filter.mp hv).2))
  have az : a <:+: z := by
    have := sub.filter (uses q)
    rw [yes] at this
    exact this
  have back : z.toFinset ⊆ a.toFinset := by
    intro e he
    obtain ⟨h, test⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    obtain ⟨pair, hr⟩ := List.mem_filter.mp h
    obtain ⟨hu,hv⟩ := uses_ends test
    have hf := retain_infix q.toFinset ((pair_mem _ _).mp pair)
    have hf' : [e.1,e.2] <:+: t := by simpa [t,retain,hu,hv] using hf
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(pair_mem _ _).mpr hf', hr⟩)
  have nz : z.Nodup := ((pairs_nodup nd).filter _).filter _
  have na : a.Nodup := nz.sublist az.sublist
  have eq : a = z := az.eq_of_length_le (by
    rw [← List.toFinset_card_of_nodup nz, ← List.toFinset_card_of_nodup na]
    exact card_le_card back)
  rw [eq] at sub
  exact sub

theorem retained_five_eight {P C : Finset (List V)} {Y : Finset V} {k : ℕ}
    (cover : Cover P Y k C) (hc : Contiguous P) (he : edgeConsistency P)
    (R : Finset (V × V)) (real : ∀ e ∈ R, ∃ p ∈ P, uses p e)
    (b : List V) (hb : b ∈ C) (q : List V) (hq : q ∈ P)
    (c : V × V → Bool) (alt : alternating c (retain R (pairs b))) :
    let s := (retain R (pairs b)).filter (uses q)
    |score c s| ≤ 1 ∧ (score c s = 0 ↔ s.length % 2 = 0) ∧
    ([score c s, score (fun v => !c v) s].count (-1)) =
      [score c s, score (fun v => !c v) s].count 1 := by
  have seg := retained_interval he R real b q (cover.lengths hc b hb).1 hq
    (cover.segment hc b hb q hq)
  have h := alternatingBound c _ (List.IsChain.infix alt seg)
  exact ⟨h.1, h.2, symmetricPhase _ _⟩

end PathDiscrepancy
