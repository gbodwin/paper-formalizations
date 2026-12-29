import LocalError.OrderedBill
namespace LocalError.Finish
open SimpleGraph Ordered DP Finset TwoDP
variable {n : ℕ}

def run (L : Table n) (P : Finset (Fin n × Fin n)) (six : Bool) (ε : ℚ) :=
  if clean L && decide (0 < ε) then
    some (compute (graph L) (List.finRange n) (weight L) P six ε)
  else none

theorem invalid (L : Table n) (P : Finset (Fin n × Fin n)) (six : Bool) (ε : ℚ)
    (h : clean L = false ∨ ε ≤ 0) : Finish.run L P six ε = none := by
  rcases h with h|h
  · simp [Finish.run,h]
  simp [Finish.run,not_lt.mpr h]

/-- §3.1 on finite positive rational input. False selects 1.1 and true selects 1.2. -/
theorem run_spec (L : Table n) (P : Finset (Fin n × Fin n)) (six : Bool) (ε : ℚ)
    (h : clean L = true) (he : 0 < ε) :
    ∃ b, Finish.run L P six ε = some b ∧ (∀ r ∈ L, weight L r.1 = r.2) ∧
      (model L h).Spans P b.output.edges (base six+(ε:ℝ)) ∧
      b.output.edges.card^power six ≤ (2*factor ⌈8/(ε:ℝ)⌉₊)^power six*n^power six*P.card ∧
      Counters n P.card b.output ∧ b.probes ≤ n*(n+2*P.card*n) ∧
      schedule n P.card L.length b ≤ allowance n P.card L.length ∧
      ∀ (first : List (Fin n)) (later : List (Edges (Fin n) × Fin n)),
        first.length = P.card → later.length = b.output.visits →
        Bill.ok (n-1) b.output.slots (bill (graph L) (List.finRange n) (weight L) first later) := by
  let _ : DecidableRel (model L h).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  have hb := compute_spec (N := model L h) (w := weight L) List.mem_finRange
    (List.nodup_finRange n) (fun _ => rfl) P six ε he
  rw [Finish.run,ite_eq_left (by simp [h,he])]
  obtain ⟨hs,hc,hw,hp⟩ := hb
  rw [Fintype.card_fin] at hc hw hp
  refine ⟨_,rfl,entry L h,hs,hc,hw,hp,budget _ hw hp,?_⟩
  intro first later ha hh
  have bm := bill_spec (N := model L h) List.mem_finRange (List.nodup_finRange n) (weight L) first later
  dsimp only at bm
  change Counters n P.card (compute (graph L) (List.finRange n) (weight L) P six ε).output at hw
  rw [Fintype.card_fin,ha,hh,hw.1,← two_mul,← hw.2.2.2] at bm
  exact bm

end LocalError.Finish
