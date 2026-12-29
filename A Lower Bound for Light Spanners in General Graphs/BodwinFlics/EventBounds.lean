import BodwinFlics.Incidences
import BodwinFlics.CycleCount

/-! §2.3. Use the actual finite set of cycles through one oriented
edge and their joins in the global experiment. -/
namespace BodwinFlics
open SimpleGraph VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n k c s d : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}

abbrev Experiment (n k s : ℕ) := Fin n × Fin n → Fin (k*s)

def shortJoins (k c s : ℕ) (q : F.Walk v u) : Finset (Experiment n k s) :=
  univ.filter (fun ω => 2*c*s + steps ω q u v ≤ 2*k)

theorem tested_joins (e : F.Adj u v) (q : F.Walk v u)
    (hp : (Walk.cons e q).IsTrail) (hl : q.length+1 = 2*k+2*c) :
    ∃ j : Fin (2*k+2*c) × Bool ↪ Fin n × Fin n,
      shortJoins k c s q = tested j (badAssignments k c s) := by
  obtain ⟨j,hj⟩ := cycle_incidence (B := k*s) e q hp hl
  exact ⟨j,by ext ω; simp [shortJoins,tested,badAssignments,hj]⟩

theorem lemma13_cycle (hk : 1 ≤ k) (hs : 1 ≤ s) (e : F.Adj u v) (q : F.Walk v u)
    (hp : (Walk.cons e q).IsCycle) (hl : (Walk.cons e q).length = 2*k+2*c) :
    (shortJoins k c s q).card * ((2*k+2*c).factorial * s^(2*k+2*c)) ≤
      Fintype.card (Experiment n k s) * 8^(2*k+2*c) := by
  obtain ⟨j,hj⟩ := tested_joins (s := s) e q hp.isTrail hl
  rw [hj]
  exact lemma13_global hk hs j

theorem cyclesThrough_spec (hk : 1 ≤ k) (e : F.Adj u v)
    (p : ↥(cyclesThrough e (2*k+2*c))) :
    (Walk.cons e p.val).IsCycle ∧ p.val.length+1 = 2*k+2*c := by
  obtain ⟨hl,hp⟩ := mem_filter.mp p.property
  exact ⟨hp,by rw [mem_finsetWalkLength_iff.mp hl]; omega⟩

theorem candidates_bound (hk : 2 ≤ k) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d) (e : F.Adj u v) (c : ℕ) :
    (cyclesThrough e (2*k+2*c)).card ≤ d^(2*c+1)*n := by
  have hF : HighGirth F (2*(k-1)) := by
    intro a p hp
    have := hg a p hp
    omega
  have hh := lemma10_edge_count hF d hd e (c+1) (by omega)
  rw [Fintype.card_fin, show 2*(k-1)+2*(c+1) = 2*k+2*c by omega,
    show 2*(c+1)-1 = 2*c+1 by omega] at hh
  exact hh

noncomputable def cycleEvents (k c s : ℕ) (e : F.Adj u v) : Finset (Experiment n k s) :=
  univ.biUnion (fun p : ↥(cyclesThrough e (2*k+2*c)) => shortJoins k c s p.val)

/-- Lemma 14 with a concrete cutoff and an actual sum over all source cycles. -/
theorem lemma14_cycles (hk : 2 ≤ k) (hs : 1 ≤ s) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d) (e : F.Adj u v)
    (hcut : 4^(c+1) * (d^(2*c+1)*n) * 8^(2*k+2*c) ≤
      (2*k+2*c).factorial * s^(2*k+2*c)) :
    4^(c+1) * (∑ p : ↥(cyclesThrough e (2*k+2*c)), (shortJoins k c s p.val).card) ≤
      Fintype.card (Experiment n k s) := by
  have hk' : 1 ≤ k := by omega
  have h (p : ↥(cyclesThrough e (2*k+2*c))) := tested_joins (s := s) e p.val
    (cyclesThrough_spec hk' e p).1.isTrail (cyclesThrough_spec hk' e p).2
  choose j hj using h
  simp_rw [hj]
  apply lemma14_count hk' hs
  rw [Fintype.card_coe]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (candidates_bound hk hg hd e c))).trans hcut

theorem cycleEvents_bound (hk : 2 ≤ k) (hs : 1 ≤ s) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d) (e : F.Adj u v)
    (hcut : 4^(c+1) * (d^(2*c+1)*n) * 8^(2*k+2*c) ≤
      (2*k+2*c).factorial * s^(2*k+2*c)) :
    4^(c+1) * (cycleEvents k c s e).card ≤ Fintype.card (Experiment n k s) :=
  (Nat.mul_le_mul_left _ card_biUnion_le).trans (lemma14_cycles hk hs hg hd e hcut)

end BodwinFlics
