import LocalError.LightRun
import LocalError.PayBits

namespace LocalError.Meter
open SimpleGraph Ordered TwoDP DP Finset Finish LocalError.Pairwise
variable {n b : ℕ} {L : Table n}

def operand (n b : ℕ) := n + lengthBits n b + (9+b)+b+1

theorem coefficient {ε : ℚ} (h : Fits b ε) (m : Bool) :
    Fits (9+b) ((base m:ℚ)+ε) ∧ Fits (9+b) (Lamp.tol (if m then 1 else 0) ε) := by
  have h1 : Fits 8 (base m) := (natural (base m)).mono (by cases m <;> decide)
  have h2 : Fits 4 (4:ℚ) := by simpa using natural 4
  have h3 : Fits 4 (if m then 1 else 0) := by
    cases m
    · exact fits_zero _
    · simpa using (natural 1).mono (by decide : 1 ≤ 4)
  constructor
  · exact (h1.add h).mono (by omega)
  unfold Lamp.tol
  rcases le_total 4 ε with h4|h4
  · rw [min_eq_left h4]
    have h5 : Fits 4 ((4:ℚ)*(if m then 1 else 0)) := by
      cases m
      · simpa using fits_zero 4
      · simpa using h2
    exact (h5.add h2).mono (by omega)
  rw [min_eq_right h4]
  exact ((h2.mul h3).add h).mono (by omega)

theorem decision (h : ∀ z ∈ L, Fits b z.2) (hc : clean L = true)
    (z : Fin n × Fin n) {c : ℚ} (hcoef : Fits (9+b) c)
    {D : Job (Fin n)}
    (hD : D = Lamp.plan (graph L) (List.finRange n) (weight L) z ∨
      ∃ H m, D = job (graph L) (List.finRange n) (weight L) H m z) :
    Fits b D.peak ∧ Fits (lengthBits n b) D.len ∧
      Fits (9+b+b) (c*D.peak) ∧ Fits (operand n b) (D.len+c*D.peak) := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  have hx : Fits b D.peak ∧ Fits (lengthBits n b) D.len := by
    cases hp : route (graph L) (List.finRange n) (weight L) z.1 z.2 with
    | none =>
      rcases hD with rfl|⟨H,m,rfl⟩ <;> simp [Lamp.plan,job,hp,blank,fits_zero]
    | some r =>
      have hu : Optimal univ (weight L) (Fintype.card (Fin n)-1) 0
          (route (model L hc).G (List.finRange n) (weight L) z.1 z.2) := by
        unfold route
        exact peakSweep_best List.mem_finRange le_rfl
      have hr := (hu.1 r hp).1
      rw [Fintype.card_fin] at hr
      have ha := path_bits h r hr
      rcases hD with rfl|⟨H,m,rfl⟩
      · simpa only [Lamp.plan,hp] using And.intro ha.1 ha.2.1
      · simpa only [job,hp] using And.intro ha.1 ha.2.1
  have hm := hcoef.mul hx.1
  exact ⟨hx.1,hx.2,hm,(hx.2.add hm).mono (by unfold operand;omega)⟩

theorem test_bits (h : ∀ z ∈ L, Fits b z.2) (hc : clean L = true)
    (z : Fin n × Fin n) {c : ℚ} (hcoef : Fits (9+b) c)
    {D : Job (Fin n)}
    (hD : D = Lamp.plan (graph L) (List.finRange n) (weight L) z ∨
      ∃ H m, D = job (graph L) (List.finRange n) (weight L) H m z)
    (K : Edges (Fin n)) {r : (graph L).Walk z.1 z.2}
    (hr : fetch (z.1,0) (table (graph L) (List.finRange n) (weight L) K z.2 0).rows = some r) :
    let x := price (weight L) r
    let y := D.len+c*D.peak
    0 ≤ x.num*y.den ∧ x.num*y.den ≤ (2:ℤ)^(2*operand n b) ∧
      0 ≤ y.num*x.den ∧ y.num*x.den ≤ (2:ℤ)^(2*operand n b) := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  have ho : Best K (weight L) (Fintype.card (Fin n)-1) 0
      (fetch (z.1,0) (table (model L hc).G (List.finRange n) (weight L) K z.2 0).rows) :=
    sweep_best List.mem_finRange le_rfl
  have hl := (ho.1 r hr).1
  rw [Fintype.card_fin] at hl
  have hu := (path_bits h r hl).2.1.mono (show lengthBits n b ≤ operand n b by unfold operand;omega)
  have hv := (decision h hc z hcoef hD).2.2.2
  rw [two_mul]
  exact ⟨(hu.cross hv).1,(hu.cross hv).2,hv.cross hu⟩
end LocalError.Meter
