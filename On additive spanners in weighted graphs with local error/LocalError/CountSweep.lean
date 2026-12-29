import LocalError.CountMin

namespace LocalError.TwoDP
open SimpleGraph Ordered Network DP Finset
variable {V B : Type} [LinearOrder B] {G : SimpleGraph V} {t : V}

structure Trace (G : SimpleGraph V) (t : V) where
  rows : Cache G t
  bill : Bill

def layer (vs : List V) (rank : (v : V) → G.Walk v t → B)
    (L : (i : V × ℕ) → List (G.Walk i.1 t)) : Trace G t :=
  let rows := (states vs 0).map fun i =>
    (⟨i,meter (rank i.1) Walk.length (L i)⟩ :
      Σ j : V × ℕ, Option (G.Walk j.1 t) × Bill)
  ⟨rows.map (fun r => ⟨r.1,r.2.1⟩), total rows fun r => r.2.2⟩

theorem rows_eq (vs : List V) (rank : (v : V) → G.Walk v t → B)
    (L : (i : V × ℕ) → List (G.Walk i.1 t)) :
    (layer vs rank L).rows = tab (states vs 0) (fun i => chooseMin (rank i.1) (L i)) := by
  simp [layer,tab,List.map_map,Function.comp_def,TwoDP.erase]

theorem layer_ok (vs : List V) (rank : (v : V) → G.Walk v t → B)
    (L : (i : V × ℕ) → List (G.Walk i.1 t)) (h k : ℕ)
    (hl : ∀ i ∈ states vs 0, (L i).length ≤ k+1)
    (hw : ∀ i ∈ states vs 0, ∀ p ∈ L i, p.length ≤ h) :
    Bill.ok h (vs.length*k) (layer vs rank L).bill := by
  unfold layer
  dsimp only
  have he : (states vs 0).length = vs.length := by
    simp [states,List.product,List.length_flatMap]
  suffices ∀ x ∈ ((states vs 0).map fun i =>
      (⟨i,meter (rank i.1) Walk.length (L i)⟩ :
        Σ j : V × ℕ, Option (G.Walk j.1 t) × Bill)), Bill.ok h k x.2.2 by
    simpa only [List.length_map,he] using total_ok (f := fun (r : Σ j : V × ℕ, Option (G.Walk j.1 t) × Bill) => r.2.2) this
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hm := (meter_ok (key := rank i.1) (cost := Walk.length) (hw i hi)).2
  exact ⟨hm.1.trans (by have := hl i hi;omega),hm.2⟩

variable [DecidableEq V] [Fintype V]

def sweep [DecidableRel G.Adj] (vs : List V) (rank : (v : V) → G.Walk v t → B) :
    ℕ → Trace G t
  | 0 => layer vs rank (fun i => stop G i.1 t)
  | h+1 =>
    let a := sweep vs rank h
    let b := layer vs rank (fun i => options univ vs a.rows i.1 i.2)
    ⟨b.rows,a.bill.plus b.bill⟩

variable [DecidableRel G.Adj]

theorem peak_rows (vs : List V) (w : Sym2 V → ℚ) (h : ℕ) :
    (TwoDP.sweep vs (fun _ => Pairwise.key w : (v : V) → G.Walk v t → _) h).rows =
      (Pairwise.peakSweep G vs w univ t 0 h).rows := by
  induction h with
  | zero => simp only [TwoDP.sweep,Pairwise.peakSweep,rows_eq]
  | succ h ih => simp only [TwoDP.sweep,Pairwise.peakSweep,rows_eq,ih]

theorem hop_rows (vs : List V) (w : Sym2 V → ℚ) (h : ℕ) :
    (TwoDP.sweep vs (fun _ => DP.score w : (v : V) → G.Walk v t → _) h).rows =
      (DP.sweep G vs w univ t 0 h).rows := by
  induction h with
  | zero => simp only [TwoDP.sweep,DP.sweep,rows_eq]
  | succ h ih => simp only [TwoDP.sweep,DP.sweep,rows_eq,ih]

end LocalError.TwoDP
