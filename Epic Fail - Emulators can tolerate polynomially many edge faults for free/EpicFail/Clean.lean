import EpicFail.Count

noncomputable section
namespace EpicFail.Three
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {f : ℕ}

theorem prune_rows (hb : B.card ≤ f * H.card) :
    ∃ J ⊆ H, H.card ≤ 2 * J.card ∧ ∀ e ∈ J, (row B e).card ≤ 2*f := by
  let J := H.filter fun e => (row B e).card ≤ 2*f
  refine ⟨J,Finset.filter_subset _ _,?_,fun _ he => (Finset.mem_filter.mp he).2⟩
  have sub : J ⊆ H := Finset.filter_subset _ _
  have cap : (H \ J).card * (2*f+1) ≤ f * H.card := by
    refine le_trans ?_ hb
    have aux := B.sum_card_fiberwise_eq_card_filter (H \ J) Prod.fst
    refine le_trans ?_ (Finset.card_filter_le B (fun p => p.1 ∈ H \ J))
    rw [← aux, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨hH,hJ⟩ := Finset.mem_sdiff.mp he
    have lt : 2*f < (row B e).card :=
      lt_of_not_ge fun h => hJ (Finset.mem_filter.mpr ⟨hH,h⟩)
    exact Nat.le_trans lt Finset.card_image_le
  by_contra hn
  have lt : H.card < 2 * (H \ J).card := by
    rw [Finset.card_sdiff_of_subset sub]; omega
  have le := Nat.mul_le_mul_left f lt.le
  nlinarith

theorem prune (hs : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (hd : Double H r 3 B) (hb : B.card ≤ f * H.card) :
    ∃ J ⊆ H, H.card ≤ 2 * J.card ∧ Clean J r B (2*f) := by
  obtain ⟨J,sub,le,sparse⟩ := prune_rows hb
  refine ⟨J,sub,le,fun x hx => hs x (sub hx),fun _ ha _ hb => hi (sub ha) (sub hb),sparse,?_⟩
  · intro C hC hc e hl
    obtain ⟨long,short⟩ := hd.2 C (hC.trans sub) hc e hl
    have ne : ∀ a, (e,a) ∈ B → a ≠ e := by
      intro a ha
      have lt : r a < r e := (Finset.mem_filter.mp (hd.1 _ ha).2).2
      exact fun eq => lt.ne (congrArg r eq)
    constructor
    · intro le
      obtain ⟨a,ha,hb⟩ := long le
      exact ⟨a,ha,ne a hb,mem_row.mpr hb⟩
    · intro le
      obtain ⟨a,ha,b,hb,hn,pa,pb⟩ := short le
      exact ⟨a,ha,b,hb,hn,ne a pa,ne b pb,mem_row.mpr pa,mem_row.mpr pb⟩

end EpicFail.Three
