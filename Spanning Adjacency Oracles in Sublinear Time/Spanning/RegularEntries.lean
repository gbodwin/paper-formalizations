import Spanning.PreparedRun

namespace Spanning.Prepare
open Color Finset Regular Shuffle
variable {n D C r : ℕ} {I : Input n}

def joint (I : Input n) (m : Mode) (D C r : ℕ) (p : Tape n) :=
  quality I.graph m D C r (output I m D C r p) ∧
  incidences I D C r p ≤ 426*n*C^2*Nat.clog 2 n + n*samples n C r

theorem joint_ok (m : Mode) (hn : 1 < n) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg I.graph v) (upper : ∀ v, deg I.graph v ≤ C*D)
    {p : Tape n} (leg : p ∈ domain I D)
    (good : passes I.graph m D C r (decodeTape I C r p)) : joint I m D C r p := by
  have scale : D ≤ C*n := by
    let v : Vertex n := ⟨0,by omega⟩
    have a := (lower v).trans (Nat.mul_le_mul_left C (card_le_univ (nb I.graph v)))
    rwa [Fintype.card_fin] at a
  obtain ⟨a,t⟩ := mem_product.mp leg
  have k := (rank_law I D C r).safe _ leg
  refine ⟨any_good I.simple hn scale b k good (enumerated I _ p.2)
    (ordered_ok (Fintype.mem_piFinset.mp t) _),?_⟩
  exact Nat.add_le_add (painting a good.1 hn scale upper) (batch_reads I _ t)

open Classical in
theorem regular_entries (I : Input n) (m : Mode) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg I.graph v) (upper : ∀ v, deg I.graph v ≤ C*D) :
    let E := domain I D
    E.Nonempty ∧ (∀ p ∈ E,
      Decodes m I (some (realize I m D C r p).val) (output I m D C r p) ∧
      (realize I m D C r p).steps ≤ budget n (samples n C r)) ∧
      n^22 * (E.filter fun p => ¬joint I m D C r p).card ≤ E.card := by
  intro E
  have a := rank_law I D C r
  refine ⟨?_,fun _ h => readers m C r h,?_⟩
  · apply card_pos.mp
    rw [a.count]
    exact Nat.mul_pos (card_pos.mpr (runs_live I.graph dp C r)) a.pos
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (a.transfer (pass_rate m hn dp cp rp lower upper))
    intro p hp
    obtain ⟨leg,no⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨leg,fun good => no (joint_ok m hn b lower upper leg good)⟩

end Spanning.Prepare
