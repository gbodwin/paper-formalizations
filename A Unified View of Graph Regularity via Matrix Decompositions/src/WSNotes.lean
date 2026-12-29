import WSMain
open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Cost
open NotesBridge
namespace SelectorRun.WS
variable {m n b s : ℕ} {A : Data m n} {L : DenseOptimizer (m+n)}

/-- Use the cached key. Empty rectangles require neither an optimizer
guarantee nor an output-size bound. -/
def normW (s : ℕ) (L : DenseOptimizer (m+n)) (ha : ∀ i j, Bits b (A i j:ℝ)) : NormAnswer :=
  if m = 0 ∨ n = 0 then ⟨0,4,0⟩ else
    let x := runW s L (LP.pad_bits ha) (unit _)
    ⟨mag x.key,x.work+4,x.queries⟩

theorem norm_spec (ha : ∀ i j, Bits b (A i j:ℝ))
    (hs : 0 < m → 0 < n → LP.OutputBound (asLP L) (b+2*(m+n)+1) s) :
    let z := normW s L ha
    z.squared = (normRun L A).squared ∧ z.work ≤ runTime (m+n) b s (m+n)+4 ∧
    z.queries = if m = 0 ∨ n = 0 then 0 else (m+n)^4 := by
  have e : W (unit (m+n)) = m+n := by simp [W,unit]
  unfold normW normRun
  split
  next => exact ⟨rfl,Nat.le_add_left _ _,rfl⟩
  next h =>
    have u : LP.OutputBound (asLP L) (b+2*W (unit (m+n))+1) s := by
      rw [e]; exact hs (by omega) (by omega)
    obtain ⟨_,k,c,q⟩ := run_spec (LP.pad_bits ha) u
    rw [e] at c q
    have z := (buffered_ok L (pad A) (unit _)).1
    have p : W (unit (m+n)) ≠ 0 := by omega
    refine ⟨?_,Nat.add_le_add_right c _,q.trans (by ring)⟩
    simp only [mag_eq,k,z,PositiveSelector.select,ite_eq_right p,Option.getD_some,SelectorRun.score_eq]

theorem notes (ha : ∀ i j, Bits b (A i j:ℝ)) (hn : ∀ i j, 0 ≤ A i j)
    (hl : 0 < m → 0 < n → LP.Exact (asLP L))
    (hs : 0 < m → 0 < n → LP.OutputBound (asLP L) (b+2*(m+n)+1) s) :
    let z := normW s L ha
    z.work ≤ runTime (m+n) b s (m+n)+4 ∧ z.queries ≤ (m+n)^4 ∧
    (z.squared:ℝ) = Notes.topCut 1 (real A)^2 ∧
    Real.sqrt (z.squared:ℝ) = Notes.topCut 1 (real A) := by
  obtain ⟨e,t,q⟩ := norm_spec ha hs
  obtain ⟨_,_,a,c⟩ := SelectorRun.notes hn hl
  exact ⟨t,by rw [q]; split <;> simp,by rw [e]; exact a,by rw [e]; exact c⟩

end SelectorRun.WS
