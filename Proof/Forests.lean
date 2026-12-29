import RobustPorts
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

def pruned (d : Rows n m) (x : ℕ) (T : Fin (q+1) → Ids m) :=
  let c := fun i => reduce d x (T i) (List.finRange m)
  (fun i => (c i).1, ∑ i,(c i).2)

attribute [local instance] Classical.propDecidable
theorem pruned_spec (hd : Represents d G w A b) (hc : Cover G A H q T)
    (hr : Connects G A q T) {x : ℕ} (hn : n+1 ≤ x) (hm : m+1 ≤ x) :
    let y := pruned d x T
    Cover G A H q y.1 ∧ Connects G A q y.1 ∧ (∀ i, NativeForest G (y.1 i)) ∧
    y.2 ≤ (q+1)*(m*Sampler.capTest x) := by
  intro y
  have hs := fun i => reduce_spec hd ((hc.subset i).trans hc.seed) hn hm (List.finRange m)
  have hsp (i) : NativeSpans G (T i) (y.1 i) := (hs i).1
  refine ⟨⟨hc.valid,hc.seed,fun i => (hsp i).1.trans (hc.subset i),?_,?_⟩,?_,?_,?_⟩
  · intro e
    apply le_trans _ (hc.load e)
    have hh : (fun a b : Fin m => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
    rw [hh]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hsp i).1 (mem_filter.mp hi).2⟩
  · intro i e he hh u v hl
    exact (hsp i).2 u v (hc.paths i e he hh u v hl)
  · exact fun u v h i => (hsp i).2 u v (hr u v h i)
  · intro i e he
    exact (hs i).2.1 e (by simp) he
  · simpa [y,pruned] using sum_le_sum (s:=univ) (fun i _ => (hs i).2.2)

end LightEFTSpanners.NativeWeighted.Layers.Exact
