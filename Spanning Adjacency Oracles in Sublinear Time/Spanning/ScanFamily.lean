import Spanning.ScanBucket

namespace Spanning.Scan
open Finset Color Multi
variable {I : Type} [Fintype I] [DecidableEq I]
  {n δ r j : ℕ} {G : Graph (Vertex n)} {m : Mode} {ell : I → ℕ} {u : I → Choices n} {o : I → Rows n}

noncomputable def prevent (G : Graph (Vertex n)) (o : I → Rows n) (m : Mode) (ell : I → ℕ) (r j : ℕ) :=
  univ.biUnion (slice (fun i => space G (ell i) r j) (fun i => reject G (o i) m (ell i) r j))

theorem scan_tail (G : Graph (Vertex n)) (o : I → Rows n) (m : Mode)
    (pos : ∀ i, 0 < ell i) (jp : 0 < j) (r : ℕ) :
    2^j * (prevent G o m ell r j).card ≤
      Fintype.card I * ((n+1+n^2)*(productSpace G ell r j).card) :=
  simultaneous _ _ fun i => scan_bound G (o i) m (pos i) jp r

theorem clearAt (leg : u ∈ productSpace G ell r j) (ok : u ∉ prevent G o m ell r j)
    (i : I) : u i ∉ reject G (o i) m (ell i) r j := by
  intro b
  apply ok
  refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro t
  by_cases eq : t = i
  · subst t
    rw [ite_eq_left rfl]
    exact b
  · rw [ite_eq_right eq]
    exact Fintype.mem_piFinset.mp leg t

noncomputable def graphAt (G : Graph (Vertex n)) (o : I → Rows n) (m : Mode) (ell : I → ℕ)
    (δ r j : ℕ) (u : I → Choices n) :=
  Table.unionGraph (fun i => single G (o i) m (ell i) r j (u i)) (deg G) ell δ

theorem pathsAt (full : ∀ i, Full G (o i)) (cover : Covers G ell δ) (leg : u ∈ productSpace G ell r j)
    (ok : u ∉ prevent G o m ell r j) :
    Spanner G (graphAt G o m ell δ r j u) m.stretch :=
  Table.stretch _ _ _ _ cover fun i v big =>
    scan_ready (full i) (Fintype.mem_piFinset.mp leg i) (clearAt leg ok i) v big

theorem volumeAt (s : Simple G) (cut : Cutoff G m δ) (jp : 0 < j)
    (le : ∀ i, ell i ≤ n) (lo : ∀ i, δ ≤ 2*ell i)
    (leg : u ∈ productSpace G ell r j) (ok : u ∉ prevent G o m ell r j) :
    r * power m δ * (graphAt G o m ell δ r j u).card ≤ totalBudget m n δ r j (Fintype.card I) := by
  let sets := fun i => (single G (o i) m (ell i) r j (u i)).output (ell i)
  have incl : graphAt G o m ell δ r j u ⊆ smallEdges G δ ∪ univ.biUnion sets := by
    intro e he
    obtain ⟨g,l|⟨i,h⟩⟩ := mem_filter.mp he
    · exact mem_union_left _ (mem_filter.mpr ⟨g,l⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨g,h⟩⟩)
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card incl).trans (card_union_le ..)))
  rw [Nat.mul_add,totalBudget]
  apply Nat.add_le_add (low_cost s cut r)
  rw [← card_univ]
  apply finite_union
  intro i _
  exact scan_size s (Fintype.mem_piFinset.mp leg i) (clearAt leg ok i) jp (le i) (lo i)

def works (G : Graph (Vertex n)) (o : I → Rows n) (m : Mode) (ell : I → ℕ) (δ r j : ℕ)
    (u : I → Choices n) :=
  let H := graphAt G o m ell δ r j u
  Spanner G H m.stretch ∧ r*power m δ*H.card ≤ totalBudget m n δ r j (Fintype.card I)

open Classical in
noncomputable def exceptionAt (G : Graph (Vertex n)) (o : I → Rows n) (m : Mode) (ell : I → ℕ) (δ r j : ℕ) :=
  (productSpace G ell r j).filter fun u => ¬works G o m ell δ r j u

theorem together (full : ∀ i, Full G (o i)) (s : Simple G) (cut : Cutoff G m δ) (cover : Covers G ell δ)
    (pos : ∀ i, 0 < ell i) (jp : 0 < j)
    (le : ∀ i, ell i ≤ n) (lo : ∀ i, δ ≤ 2*ell i) (r : ℕ) :
    2^j * (exceptionAt G o m ell δ r j).card ≤
      Fintype.card I * ((n+1+n^2)*(productSpace G ell r j).card) := by
  classical
  apply le_trans _ (scan_tail G o m pos jp r)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  obtain ⟨leg,no⟩ := mem_filter.mp hu
  by_contra ok
  exact no ⟨pathsAt full cover leg ok,volumeAt s cut jp le lo leg ok⟩

theorem ordered (s : Simple G) (hn : 2 ≤ n) (m : Mode) (r : ℕ)
    (o : Axis G (base m n) → Rows n) (full : ∀ i, Full G (o i)) :
    let b := base m n
    let δ := delta G hn b
    let ell := ellAt G b
    let j := 100*Nat.clog 2 n
    (productSpace G ell r j).Nonempty ∧ Fintype.card (Axis G b) ≤ Nat.clog 2 n+1 ∧
      n^95 * (exceptionAt G o m ell δ r j).card ≤ (productSpace G ell r j).card := by
  intro b δ ell j
  have bp : 0 < b := (base_spec m hn).1
  have t : Threshold G b δ := cutoff_threshold G hn b
  have jp : 0 < j := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hn)
  have p : ∀ i, 0 < ell i := positive bp
  have num := axis_count G b
  refine ⟨product_live G p r j,num,?_⟩
  exact high_confidence hn num
    (together full s (cutoff_exact G hn m) (occupied_cover bp t) p jp bounded (lower t) r)

end Spanning.Scan
