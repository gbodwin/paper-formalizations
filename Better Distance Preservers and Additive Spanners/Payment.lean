import Unbalanced
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {a b D E K F L : ℕ}
  {I : Initial G H a b D E L F (b*E) (b^2*E)} {P : Ledger V} {W : OrderPlan I}

theorem induced_payment (G : SimpleGraph V) (c : Conjecture.{u} K) (he : 0 < E) (S : Finset V)
    (T : Finset (V × V)) (cap : T.card^2 ≤ S.card*E^3)
    (valid : ∀ p ∈ T, ∃ (m : ℕ) (v : Walk (arcs G) p.1 p.2 m),
      G.edist p.1 p.2 = m ∧ ∀ j, j ≤ m → v.atV j ∈ S) :
    ∃ J : SimpleGraph V, J ≤ G ∧ J.edgeSet.ncard ≤ 2*K*E*S.card ∧
      ∀ p ∈ T, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  classical
  let f := fun p : ↥S × ↥S => (p.1.val,p.2.val)
  let Q := univ.filter (fun q => f q ∈ T)
  have count : Q.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · exact fun _ h => (mem_filter.mp h).2
    intro p _ q _ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have bound : Q.card^2 ≤ Fintype.card ↥S * E^3 := by
    rw [Fintype.card_coe]
    exact (Nat.pow_le_pow_left count 2).trans cap
  obtain ⟨L,sub,eq,cost⟩ := local_cube (V := ↥S) c he (G.induce (S : Set V)) Q bound
  obtain ⟨J,le,jc,jd⟩ := lift_graph G S sub
  rw [Fintype.card_coe] at cost
  refine ⟨J,le,jc.trans cost,?_⟩
  intro p hp
  obtain ⟨m,w,d,inside⟩ := valid p hp
  have left : p.1 ∈ S := by simpa only [w.first] using inside 0 (by omega)
  have right : p.2 ∈ S := by simpa only [w.last] using inside m le_rfl
  have kept := eq (⟨p.1,left⟩,⟨p.2,right⟩) (mem_filter.mpr ⟨mem_univ _,hp⟩)
  rw [d]
  exact (jd ⟨_,left⟩ ⟨_,right⟩).trans (kept.le.trans (induced_length w S inside left right))

/-- The unoptimized Lemma 24 cost. No inequality between b⁷E³ and n. -/
theorem Generated.printed_twenty_four (run : Generated I W P) (conj : Conjecture.{u} K)
    (hb : 0 < b) (he : 0 < E) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (J.edgeSet.ncard:ℝ) ≤ (2*K:ℝ)*(1+chargeRatio (Fintype.card V) b E)*
        (4^a*Fintype.card V) ∧
      ∀ c, ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  classical
  obtain ⟨R,hr,upper,pay⟩ := payment_density (Fintype.card V) hb he
  have ex (c : V) : ∃ J : SimpleGraph V, J ≤ G ∧
      J.edgeSet.ncard ≤ 2*K*R*(I.region c).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
    by_cases hc : c ∈ I.C
    · have cnt := run.unconditional_count hb (Nat.mul_pos (pow_pos hb 2) he) c
      exact induced_payment G conj hr _ (P c) (ticket_cube hb he cnt (I.volume c hc) pay)
        (fun p hp => (run.valid c p hp).2)
    exact ⟨⊥,bot_le,by simp,fun p hp => False.elim (hc (run.valid c p hp).1)⟩
  choose J sub size paid using ex
  let A := ⨆ c ∈ I.C, J c
  refine ⟨A,iSup₂_le (fun c _ => sub c),?_,?_⟩
  · have cost : A.edgeSet.ncard ≤ 2*K*R*(4^a*Fintype.card V) := by
      apply (union_bound I.C J).trans
      apply le_trans _ (Nat.mul_le_mul_left (2*K*R) I.mass)
      rw [mul_sum]
      exact sum_le_sum (fun c _ => size c)
    have bound : (A.edgeSet.ncard:ℝ) ≤ 2*K*R*(4^a*Fintype.card V:ℝ) := by exact_mod_cast cost
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left upper (by positivity)) (by positivity))
  intro c p hp
  have inc : J c ≤ A := le_iSup₂_of_le c (run.valid c p hp).1 le_rfl
  exact (SimpleGraph.edist_anti inc).trans (paid c p hp)

theorem expand_payment (a K N b E : ℕ) :
    (2*K:ℝ)*(1+chargeRatio N b E)*(4^a*N) =
      (2*K:ℝ)*4^a*N + (8*K:ℝ)*4^a*((N:ℝ)^(5/3:ℝ)/(((b:ℝ)^3)^(14/9:ℝ)*E)) := by
  unfold chargeRatio
  rw [show (5/3:ℝ) = 2/3+1 by norm_num,Real.rpow_add_of_nonneg
      (by positivity : (0:ℝ) ≤ N) (by norm_num) (by norm_num),Real.rpow_one]
  ring
end Better.Balls
