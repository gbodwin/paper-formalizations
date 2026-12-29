import IdLaw
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable

def enough (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0) (f : ℕ)
    (T : Fin (q+1) → Ids m) (e : Fin m) (U : Ids m) :=
  quota q f ≤ (univ.filter fun i => 1/16 ≤ truth G w t f (T i) e U).card

inductive History (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (t : ℝ≥0) (f : ℕ)
    (H : Ids m) (T : Fin (q+1) → Ids m) : List (Fin m) → List (Fin m) → Prop
  | nil : History G w t f H T [] []
  | skip {es R : List (Fin m)} {e : Fin m} : History G w t f H T es R →
      NativeSurvivingCovered G w t f (H ∪ R.toFinset) e → History G w t f H T (e::es) R
  | keep {es R : List (Fin m)} {e : Fin m} : History G w t f H T es R → e ∉ H →
      enough G w t f T e R.toFinset → History G w t f H T (e::es) (e::R)

theorem History.sub (h : History G w t f H T es R) : R.Sublist es := by
  induction h with
  | nil => exact .slnil
  | skip _ _ ih => exact .cons _ ih
  | keep _ _ _ ih => exact .cons_cons _ ih

theorem History.span (h : History G w t f H T es R) (ht : 1 ≤ t) :
    ∀ d ∈ es, NativeSurvivingCovered G w t f (H ∪ R.toFinset) d := by
  induction h with
  | nil => simp
  | skip _ hc ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hh
    · exact hc
    · exact ih d hh
  | @keep es R e _ _ _ ih =>
    intro d hd
    rw [List.toFinset_cons]
    rcases List.mem_cons.mp hd with rfl|hh
    · exact NativeSurvivingCovered.of_mem ht (mem_union_right _ (mem_insert_self _ _))
    · exact (ih d hh).mono (union_subset_union Subset.rfl (subset_insert _ _))

theorem decide_step (hb : Cover G A H q T) (hf : 2*f ≤ q)
    (ht : 1 ≤ t) (hist : History G w t f H T es R) (he : e ∉ H)
    (bids : Fin (q+1) → Bool)
    (hyes : ∀ i, bids i = true → 1/16 ≤ truth G w t f (T i) e R.toFinset)
    (hno : ∀ i, 1/4 ≤ truth G w t f (T i) e R.toFinset → bids i = true) :
    History G w t f H T (e::es)
      (if quota q f ≤ (univ.filter fun i => bids i = true).card then e::R else R) := by
  split
  · rename_i hy
    apply History.keep hist he
    exact hy.trans (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,hyes i (mem_filter.mp hi).2⟩))
  · rename_i hn
    apply History.skip hist
    by_cases he' : e ∈ H ∪ R.toFinset
    · exact NativeSurvivingCovered.of_mem ht he'
    apply NativeCovered.surviving
    by_contra h
    obtain ⟨F,_,_,hF,x,y,l,bad⟩ := failed_test_witness he' h
    have hc := HostCounting.two_congestion_hosts univ T F f (quota q f)
      (by simp [quota];omega) hF (fun d _ => by
        unfold HostCounting.hosts
        convert hb.load d using 3)
    exact hn (hc.trans (card_le_card fun i hi => mem_filter.mpr
      ⟨mem_univ _,hno i (necessary hb hF l bad i (mem_filter.mp hi).2)⟩))

end LightEFTSpanners.NativeWeighted.Layers.Sampler
