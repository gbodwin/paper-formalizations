import TraceWork
import PrepareVotes
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime

open Polynomial

def input (n m b q s : ℕ) := Meter.input n m b q + s + 2

noncomputable def runLaw (d : Rows n m) (A : Ids m) (r : ℚ) (b f q s : ℕ) :=
  if h : q < m ∧ A.Nonempty then
    let y := prepare d A q b h.1
    law d r b f s y.hosts y.seed (remaining y.rows y.seed)
  else Law.pure (some A)

def Paid (d : Rows n m) (A : Ids m) (r : ℚ) (b f q s limit : ℕ) :=
  let init := Tariff.initialCharge n m b q
  let x := input n m b q s
  if h : q < m ∧ A.Nonempty then
    let y := prepare d A q b h.1
    let l := remaining y.rows y.seed
    let a := reps (size n m) s
    let u := bits (size n m) m q a l.length f s
    let dec := unpack m q a l.length u f
    ∀ z : Bits m q a l.length u,
      init + (y.cost + (overhead x m q a l.length u +
        (costed d r b f a x y.hosts l (dec.value z)).2)) ≤ limit
  else init ≤ limit

theorem Paid.mono {s u v : ℕ} (h : Paid d A r b f q s u) (hle : u ≤ v) :
    Paid d A r b f q s v := by
  unfold Paid at *
  dsimp only at *
  by_cases hh : q < m ∧ A.Nonempty
  · rw [dite_eq_left hh] at h ⊢
    exact fun z => (h z).trans hle
  · rw [dite_eq_right hh] at h ⊢
    exact h.trans hle

theorem saturated (hd : Represents d G w A b) (ht : 1 < t)
    (hh : ¬ (q < m ∧ A.Nonempty)) : Result G w A q f t A := by
  have he : totalWeight w A = minimumPreserverWeight G w A q := by
    by_cases h : q < m
    · have hz : ¬ A.Nonempty := fun ha => hh ⟨h,ha⟩
      obtain ⟨B,hb,hc,_⟩ := minimumPreserverWeight_attained G w A q
      have hs : A ⊆ B := fun e he => (hz ⟨e,he⟩).elim
      exact (congrArg (totalWeight w) (Subset.antisymm hs hb.1)).trans hc
    · exact Rows.full_cost hd (by omega)
  refine ⟨⟨Subset.rfl,fun _ _ _ _ p => ⟨p,le_mul_of_one_le_left zero_le ht.le⟩⟩,?_⟩
  rw [he]
  have hL := extremalLightness_nonneg n (show (2:ℝ) < ((t+1:ℝ≥0):ℝ) by
    exact_mod_cast (show (2:ℝ≥0) < t+1 by linarith))
  apply le_mul_of_one_le_left (by positivity)
  apply one_le_mul_of_one_le_of_one_le _ (by norm_num)
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 1600000 in
theorem polynomial :
    ∃ P : Polynomial ℕ, ∀ {n m q b f s : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → Fits b r → (r:ℝ) = (t:ℝ) →
      1 < t → 2*f ≤ q →
      Paid d A r b f q s (P.eval (input n m b q s)) ∧
      (runLaw d A r b f q s).prob (fun o => ¬Good G w A q f t o) ≤ ((size n m:ℝ)^s)⁻¹ := by
  obtain ⟨P,hp⟩ := prepare_spec
  obtain ⟨Q,hq⟩ := budget_poly
  refine ⟨C 64*(X+C 1)^3 + (P+Q),?_⟩
  intro n m q b f s d G A w t r hd hall hpos hr ht hgt hf
  let x := input n m b q s
  have hi : Meter.input n m b q ≤ x := by unfold x input;omega
  have hinit := (Tariff.initial_bound n m b q).trans
    (show Meter.initial n m b q ≤ 64*(x+1)^3 by unfold Meter.initial;gcongr)
  rw [eval_add,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C,eval_add]
  unfold runLaw Paid
  dsimp only
  split
  · rename_i h
    let y := prepare d A q b h.1
    let l := remaining y.rows y.seed
    obtain ⟨hb,ho,hl,hw,hcost⟩ := hp hd hall hpos h.2 h.1
    have hs : ∀ j ∈ l, j ∈ A := fun j hj => (ho.mem _).mp (List.mem_filter.mp hj).1
    have h₁ : size n m ≤ x := by unfold x input size Meter.input;omega
    have h₂ : b ≤ x := by unfold x input Meter.input;omega
    have h₃ : s ≤ x := by unfold x input;omega
    have ha := all_tapes hd hr ht hb hs ((List.length_filter_le _ _).trans hl)
      h.1 hf h₁ h₂ h₃
    exact ⟨fun z => add_le_add hinit (add_le_add (hcost.trans (Meter.monotone_eval P hi))
      ((ha z).trans (hq x))),confidence hd hr ht hb hf h.1 hgt ho hl hw s⟩
  · rename_i h
    have hg : Good G w A q f t (some A) := ⟨A,rfl,saturated hd hgt h⟩
    refine ⟨hinit.trans (Nat.le_add_right _ _),?_⟩
    rw [Law.prob_pure,ite_eq_right (not_not.mpr hg)]
    positivity

end LightEFTSpanners.NativeWeighted.Layers.Sampler
