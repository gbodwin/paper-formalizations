import EpicFail.SCUM

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V} {f : ℕ}
  {r : Sym2 V → ℕ} {k : ℕ}

theorem bounded_partners (hb : B.card ≤ f * H.card) :
    ∃ J ⊆ H, H.card ≤ 2*J.card ∧ ∀ e ∈ J, (partners B e).card ≤ 4*f := by
  let J := H.filter fun e => (partners B e).card ≤ 4*f
  refine ⟨J,Finset.filter_subset _ _,?_,fun _ he => (Finset.mem_filter.mp he).2⟩
  have sub : J ⊆ H := Finset.filter_subset _ _
  have fibers : ∀ g : Sym2 V × Sym2 V → Sym2 V,
      ∑ e ∈ H \ J, (B.filter fun p => g p = e).card ≤ B.card := by
    intro g
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_le _ _
  have cap : (H \ J).card * (4*f+1) ≤ B.card + B.card := by
    refine le_trans ?_ (Nat.add_le_add (fibers Prod.fst) (fibers Prod.snd))
    rw [← Finset.sum_add_distrib,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨hH,hJ⟩ := Finset.mem_sdiff.mp he
    have lt : 4*f < (partners B e).card :=
      lt_of_not_ge fun h => hJ (Finset.mem_filter.mpr ⟨hH,h⟩)
    exact Nat.le_trans lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  by_contra hn
  have lt : H.card < 2 * (H \ J).card := by
    rw [Finset.card_sdiff_of_subset sub]; omega
  have le := Nat.mul_le_mul_left f lt.le
  nlinarith

def trim (J : Edges V) (B : Blocks V) := B.filter fun p => p.1 ∈ J ∧ p.2 ∈ J

theorem trim_double {J : Edges V} (hd : Double H r k B) (sub : J ⊆ H) :
    Double J r k (trim J B) := by
  constructor
  · intro p hp
    obtain ⟨h,ha,hb⟩ := Finset.mem_filter.mp hp
    exact ⟨ha,Finset.mem_filter.mpr ⟨hb,(Finset.mem_filter.mp (hd.1 p h).2).2⟩⟩
  · intro C hs hc e hl
    obtain ⟨long,short⟩ := hd.2 C (hs.trans sub) hc e hl
    have keep : ∀ a ∈ C, (e,a) ∈ B → (e,a) ∈ trim J B := fun a ha h =>
      Finset.mem_filter.mpr ⟨h,hs hl.1,hs ha⟩
    constructor
    · intro le
      obtain ⟨a,ha,hb⟩ := long le
      exact ⟨a,ha,keep a ha hb⟩
    · intro le
      obtain ⟨a,ha,b,hb,ne,pa,pb⟩ := short le
      exact ⟨a,ha,b,hb,ne,keep a ha pa,keep b hb pb⟩

theorem trim_subset (J : Edges V) (B : Blocks V) (e : Sym2 V) :
    partners (trim J B) e ⊆ partners B e := by
  intro a ha
  rcases Finset.mem_union.mp ha with h|h
  · exact Finset.mem_union_left _ (Three.mem_row.mpr
      (Finset.mem_filter.mp (Three.mem_row.mp h)).1)
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,he⟩,rfl⟩)

end EpicFail.Odd
