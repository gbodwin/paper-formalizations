import LocalError.UnitPacking

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {T H : Finset (Sym2 V)} {d : ℝ}

/-- Scan increasing weights until the first unaffordable item. -/
theorem afford (w : V → ℝ) (S : Finset V) (hd : 0 ≤ d) :
    ∃ A ⊆ S, (∑ x ∈ A, w x) ≤ d ∧
      ∀ y ∈ S, y ∉ A → (d < (∑ x ∈ A, w x) + w y) ∧ ∀ x ∈ A, w x ≤ w y := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx,hm⟩ := exists_min_image S w h
      by_cases he : w x ≤ d
      · obtain ⟨A,hA,hc,hg⟩ := ih (S.erase x) (erase_ssubset hx) (sub_nonneg.mpr he)
        have hn : x ∉ A := fun ha => (mem_erase.mp (hA ha)).1 rfl
        refine ⟨insert x A,insert_subset hx (hA.trans (erase_subset _ _)),?_,?_⟩
        · rw [sum_insert hn]; linarith
        intro y hy hny
        rw [mem_insert,not_or] at hny
        obtain ⟨h1,h2⟩ := hg y (mem_erase.mpr ⟨hny.1,hy⟩) hny.2
        refine ⟨by rw [sum_insert hn]; linarith,?_⟩
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hm _ hy
        exact h2 _ hz
      · refine ⟨∅,by simp,by simpa using hd,?_⟩
        intro y hy _
        simp only [sum_empty,zero_add]
        exact ⟨(lt_of_not_ge he).trans_le (hm _ hy),by simp⟩
    · exact ⟨∅,by simp,by simpa using hd,fun y hy => (h ⟨y,hy⟩).elim⟩

def Funded (N : Network V) (H : Finset (Sym2 V)) (d : ℝ) (u : V) : Prop :=
  ∀ v, N.G.Adj u v → s(u,v) ∉ H → ∃ A : Finset V, u ∉ A ∧
    d < (A.card+1:ℝ)*N.w s(u,v) ∧ ∀ x ∈ A, N.Route H u x (N.w s(u,v))

omit [DecidableEq V] in
theorem Funded.mono {K : Finset (Sym2 V)} {u : V} (h : N.Funded H d u) (inc : H ⊆ K) :
    N.Funded K d u := by
  intro v a e
  obtain ⟨A,h1,h2,h3⟩ := h v a (fun he => e (inc he))
  exact ⟨A,h1,h2,fun x hx => (h3 x hx).mono inc⟩

variable [Fintype V]

theorem fundVertex (N : Network V) (H : Finset (Sym2 V)) (hd : 0 ≤ d) (u : V) :
    ∃ F, N.Valid F ∧ N.weight F ≤ d ∧ N.Funded (H ∪ F) d u := by
  classical
  let S := univ.filter (fun v => N.G.Adj u v ∧ s(u,v) ∉ H)
  obtain ⟨A,hA,hc,hg⟩ := afford (fun v => N.w s(u,v)) S hd
  let F := A.image (fun x => s(u,x))
  have adj (v) (hv : v ∈ A) := (mem_filter.mp (hA hv)).2.1
  refine ⟨F,?_,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact N.G.mem_edgeSet.mpr (adj x hx)
  · unfold weight F
    rw [sum_image]
    · exact hc
    intro x hx y hy he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.2
    exact h.2.trans h.1
  intro v a e
  have hv : v ∈ S := mem_filter.mpr ⟨mem_univ _,a,fun he => e (mem_union_left _ he)⟩
  obtain ⟨h1,h2⟩ := hg v hv (fun h => e (mem_union_right _ (mem_image_of_mem _ h)))
  refine ⟨A,fun h => (adj u h).ne rfl,?_,?_⟩
  · have hu := sum_le_sum h2
    rw [sum_const,nsmul_eq_mul] at hu
    linarith
  intro x hx
  exact (step (adj x hx) (mem_union_right _ (mem_image_of_mem _ hx))).weaken (h2 x hx)

theorem budgetInit (hv : N.Valid T) (hd : 0 ≤ d) :
    ∃ H, N.Valid H ∧ T ⊆ H ∧ N.weight H ≤ N.weight T + Fintype.card V*d ∧
      ∀ u, N.Funded H d u := by
  have aux (S : Finset V) :
      ∃ H, N.Valid H ∧ T ⊆ H ∧ N.weight H ≤ N.weight T + S.card*d ∧
        ∀ u ∈ S, N.Funded H d u := by
    induction S using Finset.induction_on with
    | empty => exact ⟨T,hv,Subset.rfl,by simp,by simp⟩
    | @insert u S hu ih =>
      obtain ⟨H,hH,hi,hc,ha⟩ := ih
      obtain ⟨F,hF,hf,h⟩ := N.fundVertex H hd u
      refine ⟨H ∪ F,hH.union hF,hi.trans subset_union_left,?_,?_⟩
      · rw [card_insert_of_notMem hu,Nat.cast_succ]
        linarith [N.weight_union H F]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact h
      exact (ha x hx).mono subset_union_left
  simpa using aux univ

/-- Lemma 9. The first bound is squared to avoid rounding square roots. -/
theorem lemma9 (ht : N.UnitTree T) (hi : T ⊆ H) {u v : V} (a : N.G.Adj u v)
    (e : s(u,v) ∉ H) (h : N.Funded H d u)
    (hw : N.w s(u,v) ≤ Fintype.card V) :
    d ≤ ((N.ball H u (N.w s(u,v))).card:ℝ)^2 ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        α*N.w s(u,v) ≤ ((N.ball H u (α*N.w s(u,v))).card:ℝ) := by
  have aux (r : ℝ) (hr : r ≤ Fintype.card V) : r ≤ ((N.ball H u r).card:ℝ) := by
    apply (ball_count ht u hr).trans
    exact Nat.cast_le.mpr (card_le_card (fun _ hx => mem_ball.mpr ((mem_ball.mp hx).mono hi)))
  have hp := N.pos s(u,v)
  refine ⟨?_,fun α _ ha => aux _ ((mul_le_of_le_one_left hp.le ha).trans hw)⟩
  obtain ⟨A,hu,hd,hA⟩ := h _ a e
  have sub : insert u A ⊆ N.ball H u (N.w s(u,v)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_ball.mpr ((refl _).weaken hp.le)
    exact mem_ball.mpr (hA x hx)
  have hc := card_le_card sub
  rw [card_insert_of_notMem hu] at hc
  apply hd.le.trans
  rw [sq]
  exact mul_le_mul (by exact_mod_cast hc) (aux _ hw) hp.le (by positivity)

end LocalError.Network
