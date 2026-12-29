import VFTEmulators.UnionLinks
namespace VFTEmulators.Online.Union
open Finset Priority
noncomputable section
variable {s m d : ℕ} {j : Fin s} {r : Job m}
  {P : Finset (Node m)} {F : Finset (Vertex s m)}

def first (σ : Global s m) (S F : Finset (Vertex s m)) :=
  S.card ≤ F.card ∧ (S.card = F.card → S = F ∨
    ∃ x ∈ S \ F, ∀ y ∈ F \ S, σ x < σ y)

theorem first_lift (σ : Global s m)
    (h : wins (Priority.restrict σ j) P (inside j F)) : first σ (tag j P) F := by
  have le := smaller j F
  refine ⟨by rw [tag_size]; exact h.1.trans le,fun eq => ?_⟩
  rw [tag_size] at eq
  have e : P.card = (inside j F).card := le_antisymm h.1 (le.trans eq.ge)
  have whole : tag j (inside j F) = F :=
    eq_of_subset_of_card_le (within j F) (by rw [tag_size,← e,eq])
  rcases h.2 e with he|⟨x,hx,order⟩
  · exact .inl ((congrArg (tag j) he).trans whole)
  refine .inr ⟨(j,x),by simpa using hx,?_⟩
  intro y hy
  obtain ⟨mem,notP⟩ := mem_sdiff.mp hy
  rw [← whole] at mem
  obtain ⟨q,hq,rfl⟩ := mem_image.mp mem
  exact (compare_rank σ j x q).mp (order q (mem_sdiff.mpr
    ⟨hq,fun h0 => notP (mem_tag.mpr h0)⟩))

abbrev bad (w : Trial s m d) (p : Task s m) (F : Finset (Vertex s m)) :=
  forces (joined s m).input ((joined s m).emulator (history w) w.2 p)
    unitW 2 5 ((joined s m).ends p).1 ((joined s m).ends p).2 F

theorem local_bad (w : Trial s m d) (h : bad w (j,r) F) :
    Min.demand (sectionTape w.2 j) r (inside j F) := by
  obtain ⟨size,hx,hy,dist0⟩ := h
  refine ⟨(smaller j F).trans size,fun he => hx (mem_inside.mp he),
    fun he => hy (mem_inside.mp he),?_⟩
  have eq := (input_slice (m := m) j).reprice (emulator_slice w j r) F (ends r).1 (ends r).2
  unfold part at eq
  rw [same_prefix] at eq
  exact dist0.trans_eq eq

theorem all_taken (w : Trial s m d) (tk : (history w).takes (j,r)) :
    bad w (j,r) ((history w).fault (j,r)) := by
  have h := ((legal_order (Priority.restrict w.1 j) (sectionTape w.2 j)).2 r).1 tk
  let P := (part w j).fault r
  change bad w (j,r) (tag j P)
  refine ⟨by rw [tag_size]; exact h.1,fun e => h.2.1 (mem_tag.mp e),
    fun e => h.2.2.1 (mem_tag.mp e),?_⟩
  have eq := (input_slice (m := m) j).reprice (emulator_slice w j r) (tag j P) (ends r).1 (ends r).2
  rw [untag] at eq
  exact h.2.2.2.trans_eq eq.symm

theorem valid (w : Trial s m d) : (joined s m).Legal (history w) w.2 2 := by
  refine ⟨proper_plan s m,?_⟩
  rintro ⟨j,r⟩
  refine ⟨fun tk => all_taken w tk,?_⟩
  intro skip F size hx hy
  apply le_of_not_gt
  intro lt
  have h := local_bad (j := j) (r := r) (F := F) w ⟨size,hx,hy,lt⟩
  have cover := ((legal (sectionTape w.2 j)).2 r).2 skip
  exact h.2.2.2.not_ge (cover _ h.1 h.2.1 h.2.2.1)

def execution (w : Trial s m d) :=
  (joined s m).Legal (history w) w.2 2 ∧
  (∀ p, (joined s m).run w.2 2 (priority w.1) ((joined s m).time p) =
    ((joined s m).sp (history w) p,(joined s m).emulator (history w) w.2 p)) ∧
  (∀ p, (history w).takes p → ∀ F, bad w p F → first w.1 (priority w.1 p) F)

theorem forward (w : Trial s m d) : execution w := by
  refine ⟨valid w,fun p => (joined s m).run_eq (history w) w.2 2 (valid w)
    ((joined s m).time p),?_⟩
  rintro ⟨j,r⟩ _ F h
  exact first_lift (j := j) w.1 (ranked _ (local_bad w h))

end
end VFTEmulators.Online.Union
