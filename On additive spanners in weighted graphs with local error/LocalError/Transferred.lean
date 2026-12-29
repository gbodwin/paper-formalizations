import LocalError.Subdivision
import LocalError.Budget

namespace LocalError.Network.Transfer
open Finset SimpleGraph
variable {V W : Type} [Fintype V] [Fintype W] {N : Network V} {M : Network W}
  {T H : Finset (Sym2 V)} {U : Finset (Sym2 W)}
  {φ : V → W} {F : Finset (Sym2 V) → Finset (Sym2 W)}
  {s t : V} {α d : ℝ}

theorem inc (A : N.Transfer T M U φ F) (h : T ⊆ H) : U ⊆ F H := A.seed ▸ A.mono _ _ h

theorem cardinal (A : N.Transfer T M U φ F) : (Fintype.card V : ℝ) ≤ Fintype.card W :=
  Nat.cast_le.mpr (Fintype.card_le_of_injective _ A.inj)

theorem liftShort (A : N.Transfer T M U φ F) (p : N.G.Walk s t) (hp : N.Short p)
    (w : ℝ) (hb : ∀ e ∈ p.edges, N.w e ≤ w) :
    ∃ q : M.G.Walk (φ s) (φ t), M.Short q ∧ M.cost q = N.cost p ∧
      ∀ e ∈ q.edges, M.w e ≤ w := by
  obtain ⟨q,hq,hw⟩ := A.lift _ _ p w hb
  obtain ⟨r,hr,he⟩ := A.short p hp
  exact ⟨q,fun l => hq.le.trans (he.ge.trans (hr l)),hq,hw⟩

theorem originalNine [DecidableEq W] (A : N.Transfer T M U φ F)
    (ht : M.UnitTree U) (hi : T ⊆ H) (a : N.G.Adj s t) (e : s(s,t) ∉ H)
    (h : N.Funded H d s) (hw : N.w s(s,t) ≤ Fintype.card V) :
    d ≤ ((M.ball (F H) (φ s) (N.w s(s,t))).card:ℝ)^2 ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        α*N.w s(s,t) ≤ ((M.ball (F H) (φ s) (α*N.w s(s,t))).card:ℝ) := by
  have aux (r : ℝ) (hr : r ≤ Fintype.card V) : r ≤ ((M.ball (F H) (φ s) r).card:ℝ) := by
    apply (ball_count ht (φ s) (hr.trans A.cardinal)).trans
    exact Nat.cast_le.mpr (card_le_card (fun _ hx =>
      mem_ball.mpr ((mem_ball.mp hx).mono (A.inc hi))))
  have hp := N.pos s(s,t)
  refine ⟨?_,fun α _ ha => aux _ ((mul_le_of_le_one_left hp.le ha).trans hw)⟩
  obtain ⟨B,hu,hd,hB⟩ := h _ a e
  have sub : insert (φ s) (B.image φ) ⊆ M.ball (F H) (φ s) (N.w s(s,t)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_ball.mpr ((refl _).weaken hp.le)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_ball.mpr ((A.metric H hi _ _ _).mpr (hB v hv))
  have hc := card_le_card sub
  have hno : φ s ∉ B.image φ := by
    intro he
    obtain ⟨v,hv,he⟩ := mem_image.mp he
    exact hu (A.inj he ▸ hv)
  rw [card_insert_of_notMem hno,card_image_of_injective _ A.inj] at hc
  apply hd.le.trans
  rw [sq]
  exact mul_le_mul (by exact_mod_cast hc) (aux _ hw) hp.le (by positivity)

variable [DecidableEq V] [DecidableEq W]

theorem originalTen (A : N.Transfer T M U φ F) (ht : M.UnitTree U) (hi : T ⊆ H)
    (ha : 0 < α) (ha' : α ≤ 1) (p : N.G.Walk s t) (hs : N.Short p)
    (hw : N.peak p ≤ Fintype.card V) :
    ∃ q : M.G.Walk (φ s) (φ t), M.Short q ∧ M.cost q = N.cost p ∧
      ∃ X : Finset W, α*N.weight (buy H p)/10 ≤ (X.card:ℝ) ∧
        ∀ x ∈ X, M.Beside (F H) q x (α*N.peak p) := by
  obtain ⟨q,hq,he,hb⟩ := A.liftShort p hs _ (peak_bound p).2
  obtain ⟨X,hX,h⟩ := unitPacking ht ha.le ha' (peak_bound p).1 (hw.trans A.cardinal) q hq hb
  have sub : buy H p ⊆ p.edges.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp he)).1
  have hcost : N.weight (buy H p) ≤ N.cost p :=
    (N.weight_mono sub).trans (N.list_weight _).1
  rw [he] at hX
  refine ⟨q,hq,he,X,by linarith [mul_le_mul_of_nonneg_left hcost ha.le,Nat.cast_nonneg (α:=ℝ) X.card],?_⟩
  intro x hx
  obtain ⟨v,l,r,eq,hv⟩ := h x hx
  exact ⟨v,l,r,eq,hv.mono (A.inc hi)⟩

theorem pullSpanner (A : N.Transfer T M U φ F) {K : Finset (Sym2 W)}
    {c : ℝ} (hc : 0 ≤ c) (h : M.Spans univ K c) :
    ∃ J, N.Spans univ J c ∧ N.weight J ≤ M.weight K := by
  obtain ⟨J,hv,hw,hp⟩ := A.project K
  refine ⟨J,⟨hv,?_⟩,hw⟩
  intro z _ p hs
  obtain ⟨q,hq,he,hb⟩ := A.liftShort p hs _ (peak_bound p).2
  have hq' : M.peak q ≤ N.peak p := by
    unfold peak
    rw [fold_max_le]
    exact ⟨(peak_bound p).1,fun e he => hb e (List.mem_toFinset.mp he)⟩
  apply hp
  exact (h.2 (φ z.1,φ z.2) (mem_univ _) q hq).weaken
    (add_le_add he.le (mul_le_mul_of_nonneg_left hq' hc))

end LocalError.Network.Transfer
