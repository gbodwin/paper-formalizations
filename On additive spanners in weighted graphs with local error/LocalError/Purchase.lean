import LocalError.FirstHop
import LocalError.Seed
namespace LocalError.Ordered
open SimpleGraph Finset Network
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {s t : V}

def around [DecidableRel G.Adj] (w : Sym2 V → ℚ) (H : Finset (Sym2 V)) (p : G.Walk s t) :=
  p.support.toFinset.biUnion fun y =>
    univ.filter (fun v => G.Adj y v ∧ s(y,v) ∈ H ∧ w s(y,v) ≤ top w p)

def purchase (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (z : V × V) : Finset V × Finset (Sym2 V) :=
  match optimum vs w (top w : G.Walk z.1 z.2 → ℚ) with
  | none => (∅,∅)
  | some p => (around w H p,(p.edges.filter (fun e => decide (e ∉ H))).toFinset)

variable {N : Network V} [DecidableRel N.G.Adj] {vs : List V} {w : Sym2 V → ℚ}
  {H : Finset (Sym2 V)} {d : ℕ}

theorem around_spec (hw : ∀ e, (w e : ℝ) = N.w e) (p : N.G.Walk s t) (v : V) :
    v ∈ around w H p ↔ N.Attached H p v (N.peak p) := by
  constructor
  · intro h
    obtain ⟨y,hy,hv⟩ := mem_biUnion.mp h
    obtain ⟨a,hm,hc⟩ := (mem_filter.mp hv).2
    have he := List.mem_toFinset.mp hy
    refine ⟨y,p.takeUntil y he,p.dropUntil y he,(p.take_spec he).symm,a,hm,?_⟩
    rw [← hw,← top_cast hw]
    exact_mod_cast hc
  intro h
  obtain ⟨y,l,r,rfl,a,hm,hc⟩ := h
  refine mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr ((l.mem_support_append_iff r).mpr
    (.inl l.end_mem_support)),mem_filter.mpr ⟨mem_univ _,a,hm,?_⟩⟩
  rw [← hw,← top_cast hw] at hc
  exact_mod_cast hc

theorem purchase_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (L : N.Light d H) (z : V × V) :
    let (A,F) := purchase N.G vs w H z
    N.Valid F ∧ d * F.card ≤ 6 * A.card ∧
      N.Good (H ∪ F) z 2 ∧ ∀ v ∈ A, ∀ B, N.Rooted B v → N.Good B z 2 := by
  unfold purchase
  cases h : optimum vs w (top w : N.G.Walk z.1 z.2 → ℚ) with
  | none => exact ⟨by simp [Valid],by simp,fun r => (disconnected hv h r).elim,by simp⟩
  | some p =>
    obtain ⟨hp,hbest⟩ := optimal hv hw h
    obtain ⟨A,hA,hn⟩ := attached_count L p hp (peak_bound p).2
    have sub : A ⊆ around w H p := fun v hm => (around_spec hw p v).mpr (hn v hm)
    let F := (p.edges.filter (fun e => decide (e ∉ H))).toFinset
    have hF : F.card ≤ missing H p := List.toFinset_card_le _
    have hb (r : N.G.Walk z.1 z.2) (hr : N.Short r) :
        N.cost p + 2*N.peak p ≤ N.cost r + 2*N.peak r := by
      refine add_le_add (hp r) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← top_cast hw,← top_cast hw]
      exact_mod_cast hbest r hr
    refine ⟨?_,(Nat.mul_le_mul_left d hF).trans (hA.trans (Nat.mul_le_mul_left _ (card_le_card sub))),?_,?_⟩
    · intro e he
      exact p.edges_subset_edgeSet (List.mem_filter.mp (List.mem_toFinset.mp he)).1
    · intro r hr
      refine ⟨p,?_,(le_add_of_nonneg_right (mul_nonneg (by norm_num) (peak_bound p).1)).trans
        (hb r hr)⟩
      intro e he
      by_cases hh : e ∈ H
      · exact mem_union_left _ hh
      exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he,decide_eq_true hh⟩))
    intro v hm B hB r hr
    exact (((around_spec hw p v).mp hm).near.hit hB).weaken (hb r hr)

end LocalError.Ordered
