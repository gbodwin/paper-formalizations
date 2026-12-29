import RoundCharge
namespace LightEFTSpanners.NativeWeighted.Layers
open Finset
open scoped NNReal
variable {V E : Type*} [Fintype E]
variable {G : Graph V E} {w : E → ℝ≥0} {A H : Finset E} {q : ℕ}
variable {T : Fin (q+1) → Finset E} {t : ℝ≥0} {es : List E}
attribute [local instance] Classical.propDecidable

structure Order (w : E → ℝ≥0) (A : Finset E) (es : List E) : Prop where
  mem : ∀ e, e ∈ es ↔ e ∈ A
  unique : es.Nodup
  sorted : es.Pairwise (fun e d => w d ≤ w e)

def remaining [DecidableEq E] (es : List E) (B : Finset E) :=
  es.filter (fun e => decide (e ∉ B))

/-- Index i is activated only for i≤q. Hold the state fixed thereafter. -/
def run [DecidableEq E] (H : Finset E) (step : Fin (q+1) → Finset E → Finset E) :
    ℕ → Finset E :=
  Nat.rec H (fun i B => if h : i < q+1 then B ∪ step ⟨i,h⟩ B else B)

omit [Fintype E] in
theorem run_succ [DecidableEq E] (H : Finset E) (s : Fin (q+1) → Finset E → Finset E) (i : ℕ) :
    run H s (i+1) = if h : i < q+1 then run H s i ∪ s ⟨i,h⟩ (run H s i) else run H s i := rfl

variable {step : Fin (q+1) → Finset E → Finset E}
def CorrectStep (G : Graph V E) (w : E → ℝ≥0) (t : ℝ≥0) (T : Fin (q+1) → Finset E)
    (es : List E) (step : Fin (q+1) → Finset E → Finset E) :=
  ∀ i B, step i B = nativeGreedy G w t 0 (T i) (remaining es B)

omit [Fintype E] in
theorem increasing : Monotone (run H step) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [run_succ]
  split
  · exact subset_union_left
  · exact le_rfl

omit [Fintype E] in
theorem seed_in (step : Fin (q+1) → Finset E → Finset E) (H : Finset E) (i : ℕ) :
    H ⊆ run H step i := by
  exact (increasing (H:=H) (step:=step) (Nat.zero_le i))

omit [Fintype E] in
theorem pass_in (i : Fin (q+1)) : step i (run H step i.val) ⊆ run H step (i.val+1) := by
  rw [run_succ,dite_eq_left i.isLt]
  exact subset_union_right

theorem fresh (hb : Cover G A H q T) (ho : Order w A es) (hs : CorrectStep G w t T es step)
    (i : Fin (q+1)) {e : E} (he : e ∈ step i (run H step i.val)) (hh : e ∉ H) :
    e ∈ A ∧ e ∉ run H step i.val := by
  rw [hs] at he
  rcases mem_union.mp (nativeGreedy_subset_input _ _ _ _ _ _ he) with h|h
  · exact (hh (hb.subset i h)).elim
  obtain ⟨hm,hn⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  exact ⟨(ho.mem e).mp hm,of_decide_eq_true hn⟩

theorem valid (hb : Cover G A H q T) (ho : Order w A es) (hs : CorrectStep G w t T es step)
    (m : ℕ) : run H step m ⊆ A := by
  induction m with
  | zero => exact hb.seed
  | succ m ih =>
    rw [run_succ]
    split
    · rename_i h
      apply union_subset ih
      intro e he
      by_cases h' : e ∈ H
      · exact hb.seed h'
      · exact (fresh hb ho hs ⟨m,h⟩ he h').1
    · exact ih

theorem load (hb : Cover G A H q T) (ho : Order w A es) (hs : CorrectStep G w t T es step)
    (e : E) : (univ.filter fun i => e ∈ step i (run H step i.val)).card ≤ 2 := by
  by_cases he : e ∈ H
  · apply le_trans _ (hb.load e)
    apply card_le_card
    intro i hi
    have hm := (mem_filter.mp hi).2
    rw [hs] at hm
    rcases mem_union.mp (nativeGreedy_subset_input _ _ _ _ _ _ hm) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,h⟩
    · exact (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
        (seed_in step H i.val he)).elim
  · apply le_trans _ (show 1 ≤ (2:ℕ) by decide)
    apply card_le_one.mpr
    intro i hi j hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact ((fresh hb ho hs j h₂ he).2 (increasing h (pass_in i h₁))).elim
    · exact Fin.ext h
    · exact ((fresh hb ho hs i h₁ he).2 (increasing h (pass_in j h₂))).elim

theorem sound (hb : Cover G A H q T) (ho : Order w A es) (hs : CorrectStep G w t T es step)
    (ht : 1 ≤ t) {f : ℕ} (hf : 2*f ≤ q) : IsEFTSpanner G w A (run H step (q+1)) f t := by
  classical
  apply edgewise_replacement _ _ _ _ _ _ (valid hb ho hs _)
  intro F hF u v e hl he hne
  by_cases hh : e ∈ run H step (q+1)
  · exact NativeSurvivingCovered.of_mem ht hh F hF hne u v hl
  let B := fun i => step i (run H step i.val)
  have hcard := HostCounting.two_congestion_hosts univ B F f 1
    (by simp; omega) hF (fun d _ => load hb ho hs d)
  obtain ⟨i,hi⟩ := card_pos.mp hcard
  have hdis := (mem_filter.mp hi).2
  have hm : e ∈ remaining es (run H step i.val) :=
    List.mem_filter.mpr ⟨(ho.mem e).mpr he, decide_eq_true
      (fun h => hh (increasing i.isLt.le h))⟩
  have hc : NativeSurvivingCovered G w t 0 (B i) e := by
    dsimp only [B]
    rw [hs]
    exact nativeGreedy_covers_list _ _ _ ht _ _ _ _ hm
  obtain ⟨p,hp⟩ := hc ∅ (by simp) (by simp) u v hl
  obtain ⟨r,hr⟩ := p.transfer_faults w (D:=F) (fun _ h _ => disjoint_left.mp hdis h)
  have hsub : B i ⊆ run H step (q+1) := (pass_in i).trans (increasing i.isLt)
  exact ⟨r.mono hsub,by simpa using hr.trans_le hp⟩

end LightEFTSpanners.NativeWeighted.Layers
