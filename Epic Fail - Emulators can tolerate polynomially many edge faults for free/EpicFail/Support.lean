import EpicFail.PeelBlocks
noncomputable section
namespace EpicFail.Odd
variable {V W : Type*} [DecidableEq V] [DecidableEq W] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {k f d : ℕ}

theorem active_partners (hd : Double H r k B) (π : W → V) (lift : Sym2 V → Sym2 W)
    (back : ∀ e ∈ H, Sym2.map π (lift e) = e) {e : Sym2 V} (he : e ∈ H) :
    partners (lifted B lift) (lift e) ⊆ (partners B e).image lift := by
  intro a ha
  rcases in_partners.mp ha with h|h
  · obtain ⟨⟨x,y⟩,hp,eq⟩ := Finset.mem_image.mp h
    obtain ⟨eq',rfl⟩ := Prod.mk.inj eq
    obtain rfl := lift_inj back (hd.1 _ hp).1 he eq'
    exact Finset.mem_image.mpr ⟨y,in_partners.mpr (.inl hp),rfl⟩
  · obtain ⟨⟨x,y⟩,hp,eq⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,eq'⟩ := Prod.mk.inj eq
    obtain rfl := lift_inj back (Finset.mem_filter.mp (hd.1 _ hp).2).1 he eq'
    exact Finset.mem_image.mpr ⟨x,in_partners.mpr (.inr hp),rfl⟩

theorem support_graph (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r k B) (part : ∀ e ∈ H, (partners B e).card ≤ f)
    (hv : (vertices H).Nonempty) :
    ∃ (J : Edges ↥(vertices H)) (ρ : Sym2 ↥(vertices H) → ℕ) (A : Blocks ↥(vertices H)),
      J.card = H.card ∧ (∀ x, s(x,x) ∉ J) ∧ Set.InjOn ρ (J : Set _) ∧
      Double J ρ k A ∧ (∀ e ∈ J, (partners A e).card ≤ f) ∧
      ∀ x, (incident J x).card = (incident H x.val).card := by
  let π : ↥(vertices H) → V := Subtype.val
  let a : ↥(vertices H) := ⟨hv.choose,hv.choose_spec⟩
  let s' := fun x : V => if h : x ∈ vertices H then (⟨x,h⟩ : ↥(vertices H)) else a
  let L := Sym2.map s'
  have eq : ∀ e ∈ H, ∀ x ∈ e, π (s' x) = x := by
    intro e he x hx
    have h : x ∈ vertices H := Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩
    simp [s',h,π]
  have back : ∀ e ∈ H, Sym2.map π (L e) = e := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      unfold L
      rw [Sym2.map_mk,Sym2.map_mk,eq _ he x (by simp),eq _ he y (by simp)]
  have inc : ∀ e ∈ H.image L, Sym2.map π e ∈ H := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    rwa [back b hb]
  refine ⟨H.image L,r ∘ Sym2.map π,lifted B L,Finset.card_image_of_injOn (lift_inj back),
    fun x hx => simple (π x) (inc _ hx),fun _ ha _ hb h => project_inj back ha hb
      (hi (inc _ ha) (inc _ hb) h),lift_double simple back hd,?_,?_⟩
  · intro e he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.card_le_card (active_partners hd π L back hb)).trans
      (Finset.card_image_le.trans (part b hb))
  intro x
  have eqv : ∀ e ∈ H, x ∈ L e ↔ x.val ∈ e := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ y z =>
      have same : ∀ b ∈ s(y,z), x = s' b ↔ x.val = b := by
        intro b hb
        have g : (s' b).val = b := eq _ he b hb
        exact ⟨fun hx => (congrArg Subtype.val hx).trans g,
          fun hx => Subtype.ext (hx.trans g.symm)⟩
      unfold L
      rw [Sym2.map_mk,Sym2.mem_iff,Sym2.mem_iff,same y (by simp),same z (by simp)]
  have same : incident (H.image L) x = (incident H x.val).image L := by
    ext e
    constructor
    · intro h
      obtain ⟨hh,hx⟩ := Finset.mem_filter.mp h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,(eqv _ hb).mp hx⟩,rfl⟩
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hh,hx⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hh,(eqv _ hh).mpr hx⟩
  rw [same]
  exact Finset.card_image_of_injOn (fun _ ha _ hb => lift_inj back
    (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)

end EpicFail.Odd
