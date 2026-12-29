import LocalError.Demand

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {H K : Finset (Sym2 V)} {a b i j s t : V} {W : ℝ}

/-- Lemma 8 strengthened to a connector whose cost need only beat the
explicit detour. This distinction matters for a constrained shortest path. -/
theorem lemma8 (l : N.G.Walk s i) (p : N.G.Walk i j) (r : N.G.Walk j t)
    (hl : Uses K l) (hr : Uses K r)
    (ha : N.Route K i a W) (hb : N.Route K j b W)
    (bridge : N.Route K a b (W + N.cost p + W)) :
    N.Route K s t (N.cost (l.append (p.append r)) + 4*W) := by
  have left : N.Route K s i (N.cost l) := ⟨_,hl,le_rfl⟩
  have right : N.Route K j t (N.cost r) := ⟨_,hr,le_rfl⟩
  apply ((((left.trans ha).trans bridge).trans hb.symm).trans right).weaken
  simp only [cost_append]
  linarith

variable [DecidableEq V]

def buy (H : Finset (Sym2 V)) (p : N.G.Walk s t) : Finset (Sym2 V) :=
  (p.edges.filter (fun e => decide (e ∉ H))).toFinset

theorem buy_card (p : N.G.Walk s t) : (buy H p).card ≤ missing H p := List.toFinset_card_le _

theorem buy_valid (p : N.G.Walk s t) : N.Valid (buy H p) :=
  fun _ he => p.edges_subset_edgeSet (List.mem_filter.mp (List.mem_toFinset.mp he)).1

theorem buy_uses (p : N.G.Walk s t) (h : H ⊆ K) (hb : buy H p ⊆ K) : Uses K p := by
  intro e he
  by_cases hh : e ∈ H
  · exact h hh
  exact hb (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he,decide_eq_true hh⟩))

theorem bypass_bounds (p : N.G.Walk s t) :
    missing H p.bypass ≤ missing H p ∧ N.cost p.bypass ≤ N.cost p := by
  refine ⟨(p.edges_bypass_sublist_edges.filter _).length_le,?_⟩
  have h {u v : List (Sym2 V)} (hs : u.Sublist v) : (u.map N.w).sum ≤ (v.map N.w).sum := by
    induction hs with
    | slnil => exact le_rfl
    | cons e _ ih => simpa using ih.trans (le_add_of_nonneg_left (N.pos e).le)
    | cons_cons e _ ih => simpa using add_le_add (le_refl (N.w e)) ih
  exact h p.edges_bypass_sublist_edges

def Bridges (N : Network V) (H K : Finset (Sym2 V)) (s t : V) (k : ℕ) : Prop :=
  ∀ p : N.G.Walk s t, missing H p ≤ k → N.Route K s t (N.cost p)

theorem connector [Fintype V] (N : Network V) (H : Finset (Sym2 V)) (k : ℕ) (s t : V) :
    ∃ F, N.Valid F ∧ F.card ≤ k ∧ N.Bridges H (H ∪ F) s t k := by
  classical
  let S := (univ : Finset (N.G.Path s t)).filter (fun q => missing H q.val ≤ k)
  have mem (p : N.G.Walk s t) (h : missing H p ≤ k) : p.toPath ∈ S :=
    mem_filter.mpr ⟨mem_univ _,(bypass_bounds p).1.trans h⟩
  by_cases hex : S.Nonempty
  · obtain ⟨q,hq,hm⟩ := exists_min_image S (fun q => N.cost q.val) hex
    refine ⟨buy H q.val,buy_valid _,(buy_card _).trans (mem_filter.mp hq).2,?_⟩
    intro p hp
    exact ⟨q.val,buy_uses _ subset_union_left subset_union_right,
      (hm _ (mem p hp)).trans (bypass_bounds (H := H) p).2⟩
  · exact ⟨∅,by simp [Valid],by simp,fun p hp => (hex ⟨_,mem p hp⟩).elim⟩

end LocalError.Network
