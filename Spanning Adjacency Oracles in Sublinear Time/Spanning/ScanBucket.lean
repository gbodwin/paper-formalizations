import Spanning.ScanRows

namespace Spanning.Scan
open Finset Color Multi
variable {n l r j δ : ℕ} {G : Graph (Vertex n)} {m : Mode} {z : Choices n} {o : Rows n}

def active (G : Graph (Vertex n)) (o : Rows n) (l j : ℕ) (w : Vertex n → ℕ) :=
  fun v => (first G o (excluded l j) w v).isSome

noncomputable def rowReject (G : Graph (Vertex n)) (o : Rows n) (m : Mode) (l r j : ℕ)
    (w : Vertex n → ℕ)  :=
  rowFailures G (Spanning.targets G m (nameAt G o (excluded l j) w) (active G o l j w) l)
    l r (2*r*j)

noncomputable def reject (G : Graph (Vertex n)) (o : Rows n) (m : Mode) (l r j : ℕ) :=
  trials_bad (colors n l) (pool G (2*r*j)) (centerBad G l j) (rowReject G o m l r j)

theorem scan_bound (G : Graph (Vertex n)) (o : Rows n) (m : Mode) (lp : 0 < l) (jp : 0 < j) (r : ℕ) :
    2^j * (reject G o m l r j).card ≤ (n+1+n^2)*(space G l r j).card := by
  apply trials_bound (center_bound G lp jp)
  intro w _
  unfold rowReject
  have h := bucket_miss G m (nameAt G o (excluded l j) w) (active G o l j w) lp jp r
  rw [Fintype.card_fin] at h
  exact h

noncomputable def logRows (G : Graph (Vertex n)) (o : Rows n) (l r j : ℕ) (z : Choices n) :=
  if z.2 ∈ pool G (2*r*j) then keptStream z.2 (active G o l j z.1) else []

theorem logRows_ok (G : Graph (Vertex n)) (o : Rows n) (l r j : ℕ) (z : Choices n) :
    ∀ e ∈ logRows G o l r j z, Link G e.1 e.2 := by
  unfold logRows
  split
  · rename_i h
    exact kept_ok h _
  · simp

noncomputable def single (G : Graph (Vertex n)) (o : Rows n) (m : Mode) (l r j : ℕ) (z : Choices n) : Table G m where
  c := nameAt G o (excluded l j) z.1
  assigned := active G o l j z.1
  covered := spokeAt G o _ _
  data := build G m (nameAt G o (excluded l j) z.1) (logRows G o l r j z)
  ok := build_ok _ _ _ _ (logRows_ok G o l r j z)

theorem scan_ready (full : Full G o) (leg : z ∈ space G l r j) (ok : z ∉ reject G o m l r j)
    (v : Vertex n) (big : l ≤ deg G v) :
    (single G o m l r j z).assigned v = true := by
  have u := (trials_safe leg ok).1
  have h : assign G (excluded l j) z.1 v ≠ none := by
    intro e
    apply u
    apply mem_union_left
    exact absent (v := v) (mem_product.mp leg).1
      (mem_filter.mpr ⟨mem_univ _,big.trans (deg_le _ _)⟩) e
  exact Option.isSome_iff_ne_none.mpr (hit full h)

theorem single_size (s : Simple G) (leg : z ∈ space G l r j) (ok : z ∉ reject G o m l r j) :
    let A := chosen (excluded l j) z.1
    let t := single G o m l r j z
    r*(t.output l).card ≤ r*(n+(boxes m A).card)+(boxes m A).card*l := by
  intro A t
  have w := (mem_product.mp leg).2
  apply Table.output_size (w := z.2) s
  · exact fun _ h => selectedAt h
  · simp only [t,single,logRows,ite_eq_left w]
  · classical
    exact Classical.byContradiction fun no => (trials_safe leg ok).2 (mem_filter.mpr ⟨w,no⟩)

theorem how_many (leg : z ∈ space G l r j) (ok : z ∉ reject G o m l r j)
    (jp : 0 < j) (le : l ≤ n) :
    l*(chosen (excluded l j) z.1).card ≤ 10*n*j := by
  apply chosen_size jp le
  apply le_of_not_gt
  intro gt
  exact (trials_safe leg ok).1 (mem_union_right _ (mem_filter.mpr ⟨(mem_product.mp leg).1,gt.le⟩))

theorem scan_size (s : Simple G) (leg : z ∈ space G l r j) (ok : z ∉ reject G o m l r j)
    (jp : 0 < j) (le : l ≤ n) (lo : δ ≤ 2*l) :
    (r * power m δ)*((single G o m l r j z).output l).card ≤ budget m n δ r j := by
  have c := how_many leg ok jp le
  have h := single_size s leg ok
  cases m with
  | three =>
    simp only [boxes,card_product,card_univ,Fintype.card_fin] at h
    exact three_scale lo c h
  | five =>
    simp only [boxes,card_product] at h
    exact five_scale lo c h

end Spanning.Scan
