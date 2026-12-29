import Better.Gain
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ} {x y : V} {n : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {P : Ledger V}

theorem local_capacity {M k N : ℕ} (hb : 0 < b) (he : 0 < Z)
    (large : b^3*Q₀ ≤ 64*M)
    (quota_bound : k * quota b Z D ≤ N*multiplicity D)
    (balance : 8*N ≤ b^3*Z*Q₀^2) : k^2*b^3 ≤ M*Q₀^3 ∧ k ≤ Q₀^2 ∧ k*b^3 ≤ 8*M*Q₀ := by
  have small : k * (b^3*Z) ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < multiplicity D by unfold multiplicity; omega)
    rw [Nat.mul_assoc]
    exact quota_bound
  have all := (Nat.mul_le_mul_left 8 small).trans balance
  have narrow : 8*k ≤ Q₀^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos hb 3) he)
    convert all using 1 <;> ring
  have lin : k*b^3 ≤ 8*M*Q₀ := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    calc
      _ = (8*k)*b^3 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ narrow).trans (by
        convert Nat.mul_le_mul_right Q₀ large using 1 <;> ring)
  refine ⟨?_,by omega,lin⟩
  have step := Nat.pow_le_pow_left narrow 2
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  calc
    _ = (8*k)^2*b^3 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ step).trans (by
      convert Nat.mul_le_mul_right (Q₀^3) large using 1 <;> ring)

/-- A charging rule connects the greedy distance test to the per-cluster
capacity needed for the final replacement. -/
structure Policy (I : Initial G H a b D E K F Q₀ Z) where
  units : ℕ
  factor : ℕ
  limit : ℕ
  gain : ∀ {x y n P} (t : Track I x y n) {q}, q ∈ t.Q →
    ¬Price G H P x y (n+limit) →
    (I.score P q.center).card * factor + units ≤ (I.score (t.buy P) q.center).card * factor
  cap : ∀ {M k : ℕ}, b^3*Q₀ ≤ 64*M → k * units ≤ Fintype.card V * factor →
    k^2*b^3 ≤ M*Q₀^3 ∧ k ≤ Q₀^2 ∧ k*b^3 ≤ 8*M*Q₀

def standard (I : Initial G H a b D E K F Q₀ Z) (hb : 0 < b) (he : 0 < Z)
    (balance : 8*Fintype.card V ≤ b^3*Z*Q₀^2) : Policy I where
  units := quota b Z D
  factor := multiplicity D
  limit := allowance b D F
  gain t _ hq viol := t.gain hb he hq viol
  cap h1 h2 := local_capacity hb he h1 h2 balance

def Initial.Bounded (I : Initial G H a b D E K F Q₀ Z) (A : Policy I) (P : Ledger V) :=
  ∀ c, (P c).card * A.units ≤ (I.score P c).card * A.factor

theorem Track.keep_bound (t : Track I x y n) (A : Policy I)
    (viol : ¬Price G H P x y (n+A.limit)) (old : I.Bounded A P) :
    I.Bounded A (t.buy P) := by
  classical
  intro c
  by_cases hit : ∃ q ∈ t.Q, q.center = c
  · obtain ⟨q,hq,rfl⟩ := hit
    have one : t.tickets q.center ⊆ {(t.w.atV q.a,t.w.atV q.b)} := by
      intro p hp
      obtain ⟨u,hu,eq,rfl⟩ := (t.has_ticket _ _).mp hp
      rw [t.inject hu hq eq]
      exact mem_singleton_self _
    have count : (t.buy P q.center).card ≤ (P q.center).card+1 :=
      (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card one).trans (by simp)) _)
    apply (Nat.mul_le_mul_right _ count).trans
    rw [add_mul,one_mul]
    exact (Nat.add_le_add_right (old _) _).trans (A.gain t hq viol)
  have sub : t.buy P c ⊆ P c := by
    intro p hp
    rcases (t.bought _ _ _).mp hp with m|m
    · exact m
    obtain ⟨q,hq,eq,_⟩ := (t.has_ticket _ _).mp m
    exact False.elim (hit ⟨q,hq,eq⟩)
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans ((old c).trans
    (Nat.mul_le_mul_right _ (card_le_card (I.score_mono c (t.buy_mono P)))))

def Initial.Served (I : Initial G H a b D E K F Q₀ Z) (A : Policy I) (P : Ledger V) (p : V × V) :=
  Free G I.B p.1 → Free G I.B p.2 → ∀ n : ℕ, G.edist p.1 p.2 = n →
    Price G H P p.1 p.2 (n+A.limit)

theorem Initial.process (I : Initial G H a b D E K F Q₀ Z) (A : Policy I) (hb : 0 < b)
    (valid : I.Valid P) (bounded : I.Bounded A P) (p : V × V) :
    ∃ P' : Ledger V, P ≤ P' ∧ I.Valid P' ∧ I.Bounded A P' ∧ I.Served A P' p := by
  classical
  by_cases ok : I.Served A P p
  · exact ⟨P,le_rfl,valid,bounded,ok⟩
  unfold Initial.Served at ok
  push Not at ok
  obtain ⟨fx,fy,n,h,viol⟩ := ok
  obtain ⟨t⟩ := I.track hb fx fy h
  refine ⟨t.buy P,t.buy_mono P,t.valid_buy valid,t.keep_bound A viol bounded,?_⟩
  intro _ _ m hm
  have e : n = m := by exact_mod_cast h.symm.trans hm
  exact (t.fixed P).weaken (by omega)

/-- Process every non-bottlenecked demand. Already satisfied pairs stay
satisfied by monotonicity, including those skipped by the greedy test. -/
theorem completion (I : Initial G H a b D E K F Q₀ Z) (A : Policy I) (hb : 0 < b)
    (pairs : Finset (V × V)) :
    ∃ P : Ledger V, I.Valid P ∧ I.Bounded A P ∧ ∀ p ∈ pairs, I.Served A P p := by
  classical
  induction pairs using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅,?_,?_,by simp⟩
    · intro c p h
      simp at h
    intro c
    simp
  | @insert p pairs _ ih =>
    obtain ⟨P,hv,hb',hs⟩ := ih
    obtain ⟨P',le,valid,bounded,doneP⟩ := I.process A hb hv hb' p
    refine ⟨P',valid,bounded,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|m
    · exact doneP
    exact fun u v n h => (hs _ m u v n h).mono le

theorem Initial.capacity (I : Initial G H a b D E K F Q₀ Z) (A : Policy I)
    (bound : I.Bounded A P) (c) (hc : c ∈ I.C) :
    (P c).card^2*b^3 ≤ (ball G c (2*I.R c)).card*Q₀^3 ∧ (P c).card ≤ Q₀^2 ∧
      (P c).card*b^3 ≤ 8*(ball G c (2*I.R c)).card*Q₀ :=
  A.cap (I.volume _ hc)
    ((bound c).trans (Nat.mul_le_mul_right _ (card_le_univ _)))
end Better.Balls
