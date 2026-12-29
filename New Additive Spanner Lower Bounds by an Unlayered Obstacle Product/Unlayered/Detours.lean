import Unlayered.Pieces
namespace Unlayered.Product.Config.MoveCosts
open Grid SimpleGraph Moves
open scoped Classical
noncomputable section
variable {C : Config} {a : C.Demand} {gap : ℕ} (M : C.MoveCosts a gap)
  {u v : C.Node} {A : C.Record}

theorem quiet (hv : C.Mark v) (h : C.Quiet a u v A) :
    ∃ k, M.Good u v A k := by
  rcases h with h|⟨b,i,hi,hs,rfl,L,B,rfl,ha,hb,hl⟩
  · exact ⟨0,M.stationary (C.inner_record h) hv⟩
  · exact ⟨1,M.forward (hs.mpr rfl) hi (C.inner_record ha) hb hl⟩

theorem costly (hu : C.Mark u) (hv : C.Mark v) (h : C.Costly a u v A) :
    (gap : ℝ)/2 ≤ M.debit u v A := by
  rcases h with ⟨w,L,B,rfl,⟨b,i,hi,rfl,rfl,_,hl⟩,h⟩|
    ⟨s,t,L,B,F,rfl,⟨b,i,hi,rfl,rfl,_,hl⟩,h,c,j,hj,rfl,rfl,_,hf⟩|
    ⟨b,i,hi,hs,rfl,L,B,rfl,h,_,hl⟩
  · exact M.reverse hv hi h hl
  · exact M.zigzag hi hj h hl hf
  · exact M.different hu (fun he => Bool.false_ne_true (hs.mp he)) hi (C.inner_record h) hl

theorem estimate {p : C.product.Walk u v} {b : Bool} (h : C.Pieces a p b) :
    (b = true → (gap : ℝ)/2 ≤ M.debit u v p.edges) ∧
    (b = false → ∃ k, M.Good u v p.edges k) := by
  induction h with
  | stop hu =>
    exact ⟨by simp,fun _ => ⟨0,M.stationary (C.inCopy_nil (C.mark_core hu)) hu⟩⟩
  | @quiet u v w p q b h hp _ ih =>
    obtain ⟨k,hk⟩ := M.quiet h.2.1 hp
    constructor
    · intro hb
      rw [Walk.edges_append,M.add_debit u v w]
      linarith only [M.nonnegative hk,ih.1 hb]
    · intro hb
      obtain ⟨l,hl⟩ := ih.2 hb
      rw [Walk.edges_append]
      exact ⟨k+l,M.append hk hl⟩
  | @costly u v w p q b h hp _ ih =>
    refine ⟨fun _ => ?_,by simp⟩
    rw [Walk.edges_append,M.add_debit u v w]
    refine le_add_of_le_of_nonneg (M.costly h.1 h.2.1 hp) ?_
    cases b with
    | true => exact le_trans (by positivity) (ih.1 rfl)
    | false =>
      obtain ⟨_,hl⟩ := ih.2 rfl
      exact M.nonnegative hl

variable (p : C.product.Walk (C.pair a).1 (C.pair a).2)
include M

theorem lemma17 (h : C.Pieces a p true) :
    2*C.reference a + gap ≤ 2*p.length := by
  have he := (M.estimate h).1 rfl
  rw [M.total p] at he
  exact_mod_cast (by linarith only [he] :
    2*(C.reference a : ℝ)+gap ≤ 2*(p.length : ℝ))

theorem lemma18 (h : C.Pieces a p false) (hd : ¬ C.Covered a p.edges) :
    C.reference a + (C.m+1) ≤ p.length := by
  obtain ⟨k,hk⟩ := (M.estimate h).2 rfl
  exact M.extra p hk hd

theorem lemma19 (hp : p.IsPath) (hgap : gap ≤ C.m+1) (hd : ¬ C.Covered a p.edges) :
    2*(C.path a).length + gap ≤ 2*p.length := by
  obtain ⟨_,h,_⟩ := C.decomposition a p hp
  obtain ⟨b,hb⟩ := C.pieces a h
  rw [(C.path_spec a).1]
  cases b with
  | true => exact M.lemma17 p hb
  | false => have := M.lemma18 p hb hd;omega
end
end Unlayered.Product.Config.MoveCosts
