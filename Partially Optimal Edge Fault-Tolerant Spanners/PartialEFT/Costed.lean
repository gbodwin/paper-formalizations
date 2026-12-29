import PartialEFT.Driver

namespace PartialEFT.Meter
open Finset Graph
open scoped ENNReal

theorem degree_six (n m : ℕ) : bound n m ≤ 64*(n+m+1)^6 := by
  let s := n+m+1
  have a : n ≤ s := by unfold s; omega
  have b : m ≤ s := by unfold s; omega
  apply le_trans (b := bound s s)
  · unfold bound iteration unitCost hopCost passCost rowCost scanCost
    gcongr
  change bound s s ≤ 64*s^6
  have h : 0 < s := by unfold s; omega
  have p : ∀ i : ℕ, i ≤ 6 → s^i ≤ s^6 := fun i hi => Nat.pow_le_pow_right h hi
  have p0 : 1 ≤ s^6 := by simpa using p 0 (by decide)
  have p1 : s ≤ s^6 := by simpa using p 1 (by decide)
  unfold bound iteration unitCost hopCost passCost rowCost scanCost
  ring_nf
  have p2 := p 2 (by decide)
  have p3 := p 3 (by decide)
  have p4 := p 4 (by decide)
  have p5 := p 5 (by decide)
  omega

variable {V E : Type} [LinearOrder V] [Fintype V] [Fintype E] {k f : ℕ}

theorem costed [LinearOrder E] (G : Graph V E) {w : E → ℝ≥0∞} (hw : Monotone w)
    (A : List V) (L : List E) (all : A.toFinset = univ)
    (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f) :
    let z := execute G A L k f
    G.EFT w L.toFinset z.1.toFinset f (2*k-1) ∧
      Size (Fintype.card V) z.1.length k ((2*k-1)*f) ∧
      z.1.Nodup ∧ z.2 ≤ 64*(A.length+L.length+1)^6 := by
  obtain ⟨a,b,_⟩ := G.theorem16 hw hn hk hf L.toFinset
  have c := (execute_cost G A L k f all).trans (degree_six _ _)
  simp only [execute_value G A L k f all,sort_toFinset,length_sort,sort_nodup]
  exact ⟨a,b,trivial,c⟩

/-- Mathematical instantiation, with weight comparisons supplied by the
nonnegative extended real order and fixed label tie breaks. -/
theorem costed_all (G : Graph V E) (w : E → ℝ≥0∞)
    (A : List V) (L : List E) (all : A.toFinset = univ)
    (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f) :
    letI := weightOrder w
    let z := execute G A L k f
    G.EFT w L.toFinset z.1.toFinset f (2*k-1) ∧
      Size (Fintype.card V) z.1.length k ((2*k-1)*f) ∧
      z.1.Nodup ∧ z.2 ≤ 64*(A.length+L.length+1)^6 := by
  let _ := weightOrder w
  exact costed G (sorted w) A L all hn hk hf

section
variable [LinearOrder E]

def natKey (w : E → ℕ) (e : E) := toLex (w e,e)

abbrev natOrder (w : E → ℕ) := LinearOrder.lift' (natKey w)
  (fun _ _ h => congrArg (fun z => (ofLex z).2) h)

def weighted (G : Graph V E) (w : E → ℕ) (A : List V) (L : List E) (k f : ℕ) :=
  letI := natOrder w
  execute G A L k f

theorem costed_nat (G : Graph V E) (w : E → ℕ)
    (A : List V) (L : List E) (all : A.toFinset = univ)
    (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f) :
    let z := weighted G w A L k f
    letI := natOrder w
    G.EFT (fun e => ↑(w e)) L.toFinset z.1.toFinset f (2*k-1) ∧
      Size (Fintype.card V) z.1.length k ((2*k-1)*f) ∧
      z.1.Nodup ∧ z.2 ≤ 64*(A.length+L.length+1)^6 := by
  have hw : letI := natOrder w; Monotone (fun e => (w e : ℝ≥0∞)) := by
    intro e d h
    exact Nat.cast_le.mpr (Prod.Lex.monotone_fst (natKey w e) (natKey w d) h)
  let _ := natOrder w
  exact costed G hw A L all hn hk hf
end
end PartialEFT.Meter
