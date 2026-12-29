import EpicFail.Dispersion

noncomputable section
namespace EpicFail.Three
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {m d : ℕ} {e : Sym2 V} {u v : V}

def earlier (H : Edges V) (r : Sym2 V → ℕ) (x : V) (e : Sym2 V) :=
  Finset.univ.filter fun y => s(x,y) ∈ H ∧ r s(x,y) < r e

def few (H : Edges V) (r : Sym2 V → ℕ) (d : ℕ) (x : V) :=
  H.filter fun e => x ∈ e ∧ (earlier H r x e).card < d

theorem few_bound (hi : Set.InjOn r (H : Set (Sym2 V))) (x : V) (d : ℕ) :
    (few H r d x).card ≤ d := by
  let S := few H r d x
  by_cases hn : S.Nonempty
  · obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S r hn
    obtain ⟨heH,_,hd⟩ := Finset.mem_filter.mp he
    have sub : S.erase e ⊆ (earlier H r x e).image (fun y => s(x,y)) := by
      intro a ha
      obtain ⟨hne,ha'⟩ := Finset.mem_erase.mp ha
      obtain ⟨haH,hx,_⟩ := Finset.mem_filter.mp ha'
      have lt := lt_of_le_of_ne (hmax a ha') (fun eq => hne (hi haH heH eq))
      have ex : ∃ y, s(x,y) = a := by
        obtain ⟨⟨u,v⟩,rfl⟩ := endpoints a
        rcases Sym2.mem_iff.mp hx with rfl|rfl
        · exact ⟨_,rfl⟩
        · exact ⟨_,Sym2.eq_swap⟩
      obtain ⟨y,hy⟩ := ex
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [hy]; exact ⟨haH,lt⟩⟩,hy⟩
    have le := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem he] at le
    change S.card ≤ d
    omega
  · exact (Finset.not_nonempty_iff_eq_empty.mp hn ▸ Nat.zero_le d : S.card ≤ d)

def banned (B : Blocks V) (e : Sym2 V) := (row B e).biUnion Sym2.toFinset

def choices (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (x : V) (e : Sym2 V) :=
  earlier H r x e \ banned B e

theorem choices_size (sparse : ∀ e ∈ H, (row B e).card ≤ m) (he : e ∈ H) (hd : 2*m ≤ d)
    (hx : 3*d ≤ (earlier H r u e).card) : 2*d ≤ (choices H r B u e).card := by
  have le : (banned B e).card ≤ m*2 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right _ (sparse e he))
    intro a _
    obtain ⟨⟨x,y⟩,rfl⟩ := endpoints a
    rw [Sym2.toFinset_mk_eq]
    exact Finset.card_le_two
  have hh : (earlier H r u e).card ≤ (choices H r B u e).card + (banned B e).card :=
    Finset.card_le_card_sdiff_add_card
  omega

theorem choices_spec {z : V} (hz : z ∈ choices H r B u e) :
    s(u,z) ∈ H ∧ r s(u,z) < r e ∧ Safe B e z := by
  obtain ⟨h,hb⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hu,hr⟩ := (Finset.mem_filter.mp h).2
  exact ⟨hu,hr,fun a ha hm => hb
    (Finset.mem_biUnion.mpr ⟨a,ha,Sym2.mem_toFinset.mpr hm⟩)⟩

theorem many_paths (h : Clean H r B m) (he : e ∈ H) (hd : 2*m ≤ d)
    (hgood : ∀ x ∈ e, 3*d ≤ (earlier H r x e).card) :
    d*d ≤ (paths H r B e).card := by
  let u := (ends e).1
  let v := (ends e).2
  have eq : s(u,v) = e := spec e
  let X := choices H r B u e
  let Y := choices H r B v e
  have nx : 2*d ≤ X.card := choices_size h.sparse he hd (hgood _ (by rw [← eq]; simp))
  have ny : 2*d ≤ Y.card := choices_size h.sparse he hd (hgood _ (by rw [← eq]; simp))
  let diag := X.image (fun x => (x,x))
  have sub : (X ×ˢ Y) \ diag ⊆ paths H r B e := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hxy,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hxy
    have hab : a ≠ b := by
      rintro rfl
      exact hn (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
    obtain ⟨hau,hu,sa⟩ := choices_spec ha
    obtain ⟨hbv,hv,sb⟩ := choices_spec hb
    rw [← eq] at hu hv sa sb he
    have nav : a ≠ v := fun heq => hu.ne (by rw [heq])
    have nbu : b ≠ u := fun heq => hv.ne (by rw [heq,Sym2.eq_swap (a := v)])
    have na := h.ne hau
    have nb := h.ne hbv
    have nu := h.ne he
    apply mem_paths.mpr
    change ThreePath H r B a b u v
    exact ⟨by simp; grind,he,hau,hbv,hu,hv,sa,sb⟩
  refine le_trans ?_ (Finset.card_le_card sub)
  have le : (X ×ˢ Y).card ≤ ((X ×ˢ Y) \ diag).card + diag.card :=
    Finset.card_le_card_sdiff_add_card
  rw [Finset.card_product] at le
  have hh : diag.card ≤ X.card := Finset.card_image_le
  by_cases hz : d = 0
  · simp [hz]
  have hxy := Nat.mul_le_mul_left X.card (show d+1 ≤ Y.card by omega)
  rw [Nat.mul_succ] at hxy
  exact (Nat.mul_le_mul_right d (show d ≤ X.card by omega)).trans (by omega)

theorem path_count (h : Clean H r B m) (hd : 2*m ≤ d)
    (hn : Fintype.card V * (6*d) ≤ H.card) :
    H.card * d * d ≤ 2 * total H r B := by
  let bad := Finset.univ.biUnion (few H r (3*d))
  have hb : bad.card ≤ Fintype.card V * (3*d) := by
    simpa only [Finset.card_univ] using
      Finset.card_biUnion_le_card_mul Finset.univ (few H r (3*d)) (3*d) (fun x _ => few_bound h.inj x _)
  have good : H.card ≤ 2 * (H \ bad).card := by
    have hh : H.card ≤ (H \ bad).card + bad.card := Finset.card_le_card_sdiff_add_card
    have eq : Fintype.card V * (6*d) = 2 * (Fintype.card V * (3*d)) := by ring
    omega
  have low : (H \ bad).card * (d*d) ≤ total H r B := by
    unfold total
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.sdiff_subset (s := H) (t := bad)))
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    refine many_paths h he hd ?_
    intro x hx
    exact le_of_not_gt fun lt => hn (Finset.mem_biUnion.mpr
      ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨he,hx,lt⟩⟩)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_right _ good).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ low)

end EpicFail.Three
