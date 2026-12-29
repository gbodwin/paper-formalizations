import LocalError.Columns
namespace LocalError.TwoDP
open SimpleGraph Finset Network Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {N : Network V} {vs : List V} {w : Sym2 V → ℚ} {H : Finset (Sym2 V)} {d : ℕ}

def inspect [DecidableRel G.Adj] (w : Sym2 V → ℚ) (H : Finset (Sym2 V)) (xs : Columns G)
    (z : V × V) : Plan V :=
  match DP.fetch (z.1,0) (column z.2 xs).rows with
  | none => ⟨∅,∅,∅,∅⟩
  | some p => ⟨pay H p,around w H p,∅,∅⟩

def Ready (N : Network V) (H : Finset (Sym2 V)) (d : ℕ) (z : V × V) (a : Plan V) :=
  N.Valid a.paid ∧ d * a.paid.card ≤ 6 * a.large.card ∧
    N.Good (H ∪ a.paid) z 2 ∧ ∀ v ∈ a.large, ∀ B, N.Rooted B v → N.Good B z 2

theorem ready [DecidableRel N.G.Adj] (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (L : N.Light d H) (P : Finset (V × V)) (z : V × V) (hz : z ∈ P) :
    let xs := store vs (P.image Prod.snd) (peaks N.G vs w)
    Ready N H d z (memo vs P (inspect w H xs) z) := by
  dsimp only
  rw [memo_spec hv _ hz, inspect,column_eq hv (mem_image_of_mem Prod.snd hz),peaks,peak_rows]
  cases he : DP.fetch (z.1,0) (peakSweep N.G vs w univ z.2 0 (Fintype.card V-1)).rows with
  | none => exact ⟨by simp [Valid],by simp,fun r => (absent (w := w) hv he r).elim,by simp⟩
  | some p =>
    obtain ⟨hp,hbest⟩ := route_spec (s := z.1) (t := z.2) hv hw he
    obtain ⟨A,hA,hn⟩ := attached_count L p hp (peak_bound p).2
    have sub : A ⊆ around w H p := fun v hm => (around_spec hw p v).mpr (hn v hm)
    let F := (p.edges.filter (fun e => decide (e ∉ H))).toFinset
    have hF : F.card ≤ missing H p := List.toFinset_card_le _
    have hb (r : N.G.Walk z.1 z.2) (hr : N.Short r) :
        N.cost p + 2*N.peak p ≤ N.cost r + 2*N.peak r := by
      refine add_le_add (hp r) (mul_le_mul_of_nonneg_left (hbest r hr) (by norm_num))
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

end LocalError.TwoDP
