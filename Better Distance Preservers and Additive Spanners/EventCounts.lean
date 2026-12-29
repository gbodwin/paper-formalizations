import RealEnds
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D e K F Q Z T : ℕ}
    {I : Initial G H a b D e K F Q Z} {x y : V} {n : ℕ}
    {P : Ledger V} {xs : List (V × V)} {N : V → ℕ}

/-- Count actual pieces, even on repeated purchases of the same ticket. -/
noncomputable def Track.charges (t : Track I x y n) (c : V) : ℕ := by
  classical
  exact (t.Q.filter (fun p => p.center = c)).card

inductive Counted (I : Initial G H a b D e K F Q Z) (T : ℕ) :
    List (V × V) → Ledger V → (V → ℕ) → Prop
  | start : Counted I T [] (fun _ => ∅) (fun _ => 0)
  | skip {P : Ledger V} {xs : List (V × V)} {p : V × V} {N : V → ℕ} (run : Counted I T xs P N) (ok : Within I T P p) :
      Counted I T (p::xs) P N
  | buy {P : Ledger V} {xs : List (V × V)} {x y : V} {n : ℕ} {N : V → ℕ} (run : Counted I T xs P N) (t : Track I x y n)
      (fx : Free G I.B x) (fy : Free G I.B y) (av : t.Avoid)
      (fail : ¬Price G H P x y (n+T)) :
      Counted I T ((x,y)::xs) (t.buy P) (fun c => N c+t.charges c)

theorem count_iff : Checked I T xs P ↔ ∃ N, Counted I T xs P N := by
  constructor
  · intro run
    induction run with
    | start => exact ⟨_,.start⟩
    | skip _ ok ih => exact ⟨_,.skip ih.choose_spec ok⟩
    | buy _ t fx fy av fail ih => exact ⟨_,.buy ih.choose_spec t fx fy av fail⟩
  rintro ⟨N,run⟩
  induction run with
  | start => exact .start
  | skip _ ok ih => exact .skip ih ok
  | buy _ t fx fy av fail ih => exact .buy ih t fx fy av fail

theorem Counted.payment (run : Counted I T xs P N) (hb : 0 < b) (hz : 0 < Z)
    (room : allowance b D F ≤ T) (c : V) : N c*(b^3*Z) ≤ Fintype.card V := by
  classical
  suffices N c*(b^3*Z) ≤ (I.score P c).card from this.trans (card_le_univ _)
  induction run with
  | start => simp
  | skip _ _ ih => exact ih
  | @buy P _ x y n N _ t _ _ _ fail ih =>
    dsimp only
    by_cases hit : ∃ p ∈ t.Q, p.center = c
    · obtain ⟨q,hq,rfl⟩ := hit
      have unit : t.charges q.center = 1 := by
        unfold Track.charges
        apply card_eq_one.mpr
        refine ⟨q,?_⟩
        ext p
        rw [mem_filter,mem_singleton]
        exact ⟨fun h => t.inject h.1 hq h.2,by rintro rfl;exact ⟨hq,rfl⟩⟩
      have inc := t.gain hb hz hq (P := P)
        (fun p => fail (p.weaken (Nat.add_le_add_left room _)))
      unfold quota at inc
      rw [← Nat.add_mul] at inc
      rw [unit,add_mul,one_mul]
      exact (Nat.add_le_add_right ih _).trans (Nat.le_of_mul_le_mul_right inc
        (show 0 < multiplicity D by unfold multiplicity;omega))
    have zero : t.charges c = 0 := by
      unfold Track.charges
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun p hp e => hit ⟨p,hp,e⟩))
    rw [zero,add_zero]
    exact ih.trans (card_le_card (I.score_mono c (t.buy_mono P)))
end Better.Balls
