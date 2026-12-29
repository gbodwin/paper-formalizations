import IdOrder
import IdBudget
import PortWidth
namespace LightEFTSpanners.NativeWeighted.Layers
open Finset Raw Raw.Binary CorrectedRuntime Polynomial
open scoped NNReal
variable {n m q b : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}

/-- Complete deterministic job. Every nonempty unsaturated input constructs
the port records, runs the actual priced seed and packing machines, projects
their IDs and performs the residual passes. -/
def active (d : Rows n m) (A : Ids m) (q b : ℕ) (r : ℚ) (h : q < m) : Ids m × ℕ :=
  let p := Ports.product d q
  let z := p.prepare A (p.records d A) q
  let y := d.loop r b (d.sorted A) z.1 z.2.1 (q+1)
  (y.1,z.2.2 + (Meter.scans ⟨n,m,b,q,h⟩ + y.2))

def job (d : Rows n m) (A : Ids m) (q b : ℕ) (r : ℚ) : Ids m × ℕ :=
  let z := if h : q < m then
             if A.Nonempty then active d A q b r h else (A,0)
           else (A,0)
  (z.1,Meter.initial n m b q + z.2)

def Meets (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (A : Ids m) (q f : ℕ)
    (t : ℝ≥0) (S : Ids m) :=
  IsEFTSpanner G w A S f t ∧
    (totalWeight w S : ℝ) ≤
      (1+2*extremalLightness n ((t+1:ℝ≥0):ℝ))*6*(minimumPreserverWeight G w A q : ℝ)

set_option maxHeartbeats 1300000 in
theorem active_poly :
    ∃ P : Polynomial ℕ, ∀ {n m q b f : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → Fits b r → (r:ℝ) = (t:ℝ) →
      1 < t → 2*f ≤ q → A.Nonempty → ∀ h : q < m,
      Meets G w A q f t (active d A q b r h).1 ∧
      (active d A q b r h).2 ≤ P.eval (Meter.input n m b q) := by
  obtain ⟨p,hp⟩ := Ports.prepare_spec
  obtain ⟨P,hP⟩ := Meter.bound p
  refine ⟨P,?_⟩
  intro n m q b f d G A w t r hd hall hpos hr ht ht' hf ha h
  let D : Meter.Dim := ⟨n,m,b,q,h⟩
  let j := Ports.product d q
  let xs := j.records d A
  let z := j.prepare A xs q
  have hj := Ports.product_layout hd hall q
  obtain ⟨hv,hg,hw,_⟩ := Ports.encode_spec hj ha hd hpos
  obtain ⟨hc,hc',hcost⟩ := hp hj ha hv hg hw (Rows.dimensions hd ha q)
  obtain ⟨ho,hl⟩ := Rows.sorted_spec hd
  obtain ⟨hs,hlight,htime⟩ := Rows.execute hd ho hc hr ht ht' hf hc'
  refine ⟨⟨hs,hlight⟩,?_⟩
  have hsize : size xs q 1 0 1 0 ≤ Meter.frontSize D := Ports.width_bound hj ha hd hpos
  apply le_trans _ (hP D)
  exact Nat.add_le_add (hcost.trans (Meter.monotone_eval p hsize))
    (Nat.add_le_add_left (htime.trans (Nat.mul_le_mul_left (q+1) (Nat.mul_le_mul_right _ hl))) _)

theorem unchanged {f : ℕ} (hd : Represents d G w A b) (ht : 1 < t)
    (h : ¬ A.Nonempty ∨ m ≤ q) : Meets G w A q f t A := by
  have he : totalWeight w A = minimumPreserverWeight G w A q := by
    rcases h with h|h
    · obtain ⟨B,hb,hc,_⟩ := minimumPreserverWeight_attained G w A q
      have hh : A ⊆ B := fun e he => (h ⟨e,he⟩).elim
      exact (congrArg (totalWeight w) (Subset.antisymm hh hb.1)).trans hc
    · exact Rows.full_cost hd h
  refine ⟨⟨Subset.rfl,fun _ _ _ _ p => ⟨p,le_mul_of_one_le_left zero_le ht.le⟩⟩,?_⟩
  rw [he]
  have hL := extremalLightness_nonneg n (show (2:ℝ) < ((t+1:ℝ≥0):ℝ) by
    exact_mod_cast (show (2:ℝ≥0) < t+1 by linarith))
  exact le_mul_of_one_le_left (by positivity) (by linarith)

theorem polynomial_job :
    ∃ P : Polynomial ℕ, ∀ {n m q b f : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → Fits b r → (r:ℝ) = (t:ℝ) →
      1 < t → 2*f ≤ q →
      Meets G w A q f t (job d A q b r).1 ∧
      (job d A q b r).2 ≤ P.eval (Meter.input n m b q) := by
  obtain ⟨P,hP⟩ := active_poly
  refine ⟨C 64*(X+C 1)^3 + P,?_⟩
  intro n m q b f d G A w t r hd hall hp hr ht ht' hf
  have init : (C 64*(X+C 1)^3 : Polynomial ℕ).eval (Meter.input n m b q) =
      Meter.initial n m b q := by simp [Meter.initial]
  rw [eval_add,init]
  unfold job
  split
  · rename_i h
    split
    · rename_i ha
      obtain ⟨hs,hc⟩ := hP hd hall hp hr ht ht' hf ha h
      exact ⟨hs,Nat.add_le_add_left hc _⟩
    · exact ⟨unchanged hd ht' (Or.inl (by assumption)),Nat.add_le_add_left (Nat.zero_le _) _⟩
  · exact ⟨unchanged hd ht' (Or.inr (by omega)),Nat.add_le_add_left (Nat.zero_le _) _⟩

end LightEFTSpanners.NativeWeighted.Layers
