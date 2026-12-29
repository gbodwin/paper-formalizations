import LocalError.TwoOperands
import LocalError.FourBudget

namespace LocalError.Meter
open SimpleGraph Ordered TwoDP DP Finset
variable {V : Type} [DecidableEq V] {N : Network V} [DecidableRel N.G.Adj] {G : SimpleGraph V}
    {t s : V} {H : Finset (Sym2 V)} {k b h : ℕ} {vs : List V} {w : Sym2 V → ℚ}

theorem offer (hv : ∀ v, v ∈ vs) (hb : b ≤ k) {p : N.G.Walk s t}
    (hm : p ∈ options H vs (DP.sweep N.G vs w H t k h).rows s b) :
    p.length ≤ h+1 := by
  rcases List.mem_append.mp hm with hs|hs
  · simp [stop_short hs]
  obtain ⟨v,_,ha⟩ := List.mem_filterMap.mp hs
  unfold extend at ha
  split at ha
  · split at ha
    · obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp ha
      have hh : Best H w h (b - toll H s v)
          (fetch (v,b-toll H s v) (DP.sweep N.G vs w H t k h).rows) :=
        sweep_best hv ((Nat.sub_le b _).trans hb)
      simpa using (hh.1 q hq).1
    · contradiction
  · contradiction

def cell (vs : List V) (w : Sym2 V → ℚ) (u : ℕ)
    (L : (i : V × ℕ) → List (G.Walk i.1 t)) : Trace G t :=
  let rows := (states vs u).map fun i =>
    (⟨i,meter (DP.score w) Walk.length (L i)⟩ :
      Σ j : V × ℕ, Option (G.Walk j.1 t) × Bill)
  ⟨rows.map (fun r => ⟨r.1,r.2.1⟩), total rows fun r => r.2.2⟩

omit [DecidableEq V] in
theorem erase_cell (vs : List V) (w : Sym2 V → ℚ) (u : ℕ)
    (L : (i : V × ℕ) → List (G.Walk i.1 t)) :
    (cell vs w u L).rows = tab (states vs u) (fun i => chooseMin (DP.score w) (L i)) := by
  simp [cell,tab,List.map_map,Function.comp_def,TwoDP.erase]

omit [DecidableEq V] in
theorem cell_spec (vs : List V) (w : Sym2 V → ℚ) (u : ℕ)
    (L : (i : V × ℕ) → List (G.Walk i.1 t)) (h k : ℕ)
    (hl : ∀ i ∈ states vs u, (L i).length ≤ k+1)
    (hw : ∀ i ∈ states vs u, ∀ p ∈ L i, p.length ≤ h) :
    Bill.ok h (vs.length*(u+1)*k) (cell vs w u L).bill := by
  unfold cell
  dsimp only
  have he : (states vs u).length = vs.length*(u+1) := by
    simp [states,List.product,List.length_flatMap]
  suffices ∀ x ∈ ((states vs u).map fun i =>
      (⟨i,meter (DP.score w) Walk.length (L i)⟩ :
        Σ j : V × ℕ, Option (G.Walk j.1 t) × Bill)), Bill.ok h k x.2.2 by
    simpa only [List.length_map,he] using total_ok (f := fun (r : Σ j : V × ℕ, Option (G.Walk j.1 t) × Bill) => r.2.2) this
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hm := (meter_ok (key := DP.score w) (cost := Walk.length) (hw i hi)).2
  exact ⟨hm.1.trans (by have := hl i hi;omega),hm.2⟩

def metered (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (t : V) (k : ℕ) : ℕ → Trace G t
  | 0 => cell vs w k (fun i => stop G i.1 t)
  | h+1 =>
    let a := metered G vs w H t k h
    let b := cell vs w k (fun i => options H vs a.rows i.1 i.2)
    ⟨b.rows,a.bill.plus b.bill⟩


theorem erase_trace [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) (H : Finset (Sym2 V)) (h : ℕ) :
    (metered G vs w H t k h).rows = (DP.sweep G vs w H t k h).rows := by
  induction h with
  | zero => simp only [metered,DP.sweep,erase_cell]
  | succ h ih => simp only [metered,DP.sweep,erase_cell,ih]


theorem metered_work (hv : ∀ v, v ∈ vs) (w : Sym2 V → ℚ) (H : Finset (Sym2 V)) (t : V) (k h : ℕ) :
    Bill.ok h (h*(vs.length*(k+1)*vs.length)) (metered N.G vs w H t k h).bill := by
  induction h with
  | zero =>
    simpa only [Nat.zero_mul,Nat.mul_zero,metered] using
        cell_spec vs w k (fun i => stop N.G i.1 t) 0 0 (fun i _ => stop_count N.G i.1 t)
          (fun _ _ _ hm => (stop_short hm).le)
  | succ h ih =>
    let T := metered N.G vs w H t k h
    let L := fun i : V × ℕ => options H vs T.rows i.1 i.2
    have hl (i) (_ : i ∈ states vs k) : (L i).length ≤ vs.length+1 := by
      unfold L options
      rw [List.length_append,Nat.add_comm]
      exact Nat.add_le_add (List.length_filterMap_le _ _) (stop_count ..)
    have hw (i) (hi : i ∈ states vs k) (p) (hp : p ∈ L i) : p.length ≤ h+1 := by
      obtain ⟨s,b⟩ := i
      have hb : b ≤ k := by simpa using (List.mem_product.mp hi).2
      unfold L T at hp
      rw [erase_trace] at hp
      exact offer hv hb hp
    have ha : Bill.ok (h+1) (h*(vs.length*(k+1)*vs.length)) T.bill :=
      ⟨ih.1,ih.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ h)))⟩
    rw [Nat.succ_mul]
    exact Bill.merge ha (cell_spec vs w k L _ _ hl hw)
end LocalError.Meter
