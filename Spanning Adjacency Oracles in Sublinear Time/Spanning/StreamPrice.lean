import Spanning.DictPrep

namespace Spanning.Prepare
open Finset Color Regular Multi Scan
variable {n k D C l r j : ℕ} {G : Graph (Vertex n)} {z : Choices n}

theorem stream_limit {w : Vertex n → Finset (Vertex n)} (leg : w ∈ pool G k) :
    (stream w).length ≤ n*k := by
  rw [stream,length_toList]
  apply le_trans (card_biUnion_le_card_mul _ _ k ?_)
  · simp
  intro v _
  apply card_image_le.trans
  have a := (mem_powersetCard.mp (Fintype.mem_piFinset.mp leg v)).2
  rw [a]
  exact min_le_left _ _

theorem log_limit (o : Rows n) (leg : z ∈ space G l r j) :
    (logRows G o l r j z).length ≤ n*(2*r*j) := by
  have a := (mem_product.mp leg).2
  rw [logRows,ite_eq_left a,keptStream]
  exact (List.length_filter_le ..).trans (stream_limit a)

def budget (n k : ℕ) :=
  n*(25*height n+37)+n*k*(60*height n+73)+11

noncomputable def makeRegular (G : Graph (Vertex n)) (m : Mode) (D C : ℕ) (z : Choices n) :=
  assemble m (centers G D C z.1) (stream z.2)

theorem regular_cost (s : Simple G) (leg : z ∈ runs G D C r) (m : Mode) :
    let t := makeRegular G m D C z
    t.steps ≤ budget n (samples n C r) ∧ ready (some t.val) ∧
      ∀ u v, (check m t.val u v).val = (check m (Regular.pack m G D C z) u v).val := by
  have h := (mem_product.mp leg).2
  obtain ⟨a,b,q⟩ := assemble_ok s (spoke G (range (D-100*C*Nat.clog 2 n)) z.1)
    m (stream z.2) (stream_ok h)
  refine ⟨q.trans ?_,b,a.same_query m⟩
  unfold budget
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (stream_limit h)) _) _

noncomputable def makeLayer (G : Graph (Vertex n)) (o : Rows n) (m : Mode)
    (l r j : ℕ) (z : Choices n) :=
  assemble m (nameAt G o (excluded l j) z.1) (logRows G o l r j z)

theorem layer_cost (s : Simple G) (leg : z ∈ space G l r j) (o : Rows n) (m : Mode) (b : l ≤ n) :
    let q := makeLayer G o m l r j z
    let t := Scan.single G o m l r j z
    let x : GeneralRead.Layer n := ⟨q.val,t.assigned,2*l⟩
    q.steps ≤ budget n (2*r*j) ∧ GeneralRead.Valid x ∧
      ∀ deg u v, (GeneralRead.atLayer m x u v (min (deg u) (deg v))).val =
        t.accepts deg l (key u v) := by
  obtain ⟨a,c,q⟩ := assemble_ok s (spokeAt G o (excluded l j) z.1)
    m (logRows G o l r j z) (logRows_ok G o l r j z)
  refine ⟨q.trans ?_,⟨a.edges.safe,a.pairs.safe,Nat.mul_le_mul_left 2 b⟩,
    layer_test (t := Scan.single G o m l r j z) a l⟩
  unfold budget
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (log_limit o leg)) _) _

end Spanning.Prepare
