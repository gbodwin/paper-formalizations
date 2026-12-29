import PublicGoods.PackJob
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {n b c : ℕ}

def fluxWidth (n b : ℕ) := b + n*(b+1) + 1
def packWidth (n b c : ℕ) := c + fluxWidth n b + n*(fluxWidth n b+c+1)

theorem flux_width {w : MatrixQ n} (hw : ∀ i j, Small b (w i j)) (S : Finset (Fin n)) (i j : Fin n) :
    Small (fluxWidth n b) (flux S w i j) := by
  apply (hw i j).sub
  split
  · exact (Small.total S _ (fun t _ => hw t i)).mono (Nat.mul_le_mul_right _
      (by simpa using S.card_le_univ))
  exact Small.zero _

theorem pack_width (ids : List (Fin n)) {w : MatrixQ n} {x : QV n}
    (hw : ∀ i j, Small b (w i j)) (hx : ∀ i, Small c (x i)) :
    light (packJob ids w x) (packWidth n b c) ∧
      (packJob ids w x).length = 1 + (3*ids.length + n) := by
  have hq : c ≤ packWidth n b c := by unfold packWidth; omega
  have hc (i) := (hx i).mono hq
  have hs : ∀ r ∈ residualRows ids w x, Sized (packWidth n b c) r := by
    simp only [residualRows,List.forall_mem_append,List.forall_mem_map]
    refine ⟨⟨fun i _ => ⟨hc i,fun j => ?_⟩,fun i _ => ?_⟩,fun i _ => ?_⟩
    · simp only [ceilingRow]
      split
      · exact (Small.one _).neg
      exact Small.zero _
    · simp only [Sized,lockRow]
      constructor
      · split
        · exact (hc i).neg
        exact Small.zero _
      intro j
      split
      · exact Small.one _
      exact Small.zero _
    simp only [Sized,flowRow]
    constructor
    · apply (Small.total ids.toFinset _ (fun j _ =>
        (flux_width hw ids.toFinset i j).mul (hx j))).mono
      have hl : ids.toFinset.card ≤ n := by simpa using ids.toFinset.card_le_univ
      exact (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left _ _)
    intro j
    split
    · exact (flux_width hw _ i j).neg.mono (by unfold packWidth; omega)
    exact Small.zero _
  constructor
  · simp only [light,packJob,unitJob,hardJob,List.forall_mem_append,List.forall_mem_map,
      List.mem_singleton,forall_eq]
    refine ⟨⟨Small.one _,Small.zero _,fun _ => (Small.one _).neg⟩,
      fun r hr => ⟨Small.zero _,hs r hr⟩,fun r hr => ⟨Small.zero _,?_⟩⟩
    exact caps_width (c := (1 : QV n)) (fun _ => Small.one _) ids r hr
  simp only [packJob,unitJob,hardJob,List.length_append,List.length_map,List.length_cons,
    List.length_nil,residual_length,caps,List.length_finRange]

end PublicGoods.Exact.Bits
