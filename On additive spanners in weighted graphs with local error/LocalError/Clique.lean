import LocalError.BadLight

/-! Exact complete-graph comparison at v2 L225–226. -/
noncomputable section
namespace LocalError.Clique
open SimpleGraph Finset Network
variable {V : Type} [Fintype V] [DecidableEq V]

def unit (V : Type) : Network V := ⟨⊤,fun _ => 1,fun _ => one_pos⟩

def star (r : V) := (univ.erase r).image fun v => s(r,v)

def full (V : Type) [Fintype V] [DecidableEq V] := (⊤ : SimpleGraph V).edgeFinset

omit [DecidableEq V] [Fintype V] in
theorem unit_w (H : Finset (Sym2 V)) : (unit V).weight H = H.card := by
  simp [weight,unit]

theorem star_card (r : V) : (star r).card + 1 = Fintype.card V := by
  rw [star,card_image_of_injective _ (by intro x y he; exact Sym2.congr_right.mp he)]
  simpa using card_erase_add_one (mem_univ r)

theorem via (r v : V) : (unit V).Route (star r) r v 1 := by
  by_cases hv : v = r
  · subst v; exact (Network.refl r).weaken zero_le_one
  have a : (unit V).G.Adj r v := (top_adj _ _).mpr (Ne.symm hv)
  have h : s(r,v) ∈ star r := mem_image_of_mem _ (mem_erase.mpr ⟨hv,mem_univ _⟩)
  exact step a h

theorem star_ok (r : V) : (unit V).Valid (star r) ∧ (unit V).Connected (star r) ∧
    ∀ T, (unit V).Connected T → (unit V).weight (star r) ≤ (unit V).weight T := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (unit V).G.mem_edgeSet.mpr ((top_adj _ _).mpr (mem_erase.mp hv).1.symm)
  · intro x y
    obtain ⟨p,hp,_⟩ := (via r x).symm.trans (via r y)
    exact ⟨p,hp⟩
  intro T ht
  rw [unit_w,unit_w]
  exact_mod_cast (show (star r).card ≤ T.card by
    have := ht.card_lower
    have := star_card r
    omega)

theorem twice_choose (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,mul_add,ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one];ring

theorem full_cost (r : V) :
    2*(unit V).weight (full V) = Fintype.card V * (unit V).weight (star r) := by
  rw [unit_w,unit_w,full,card_edgeFinset_top_eq_card_choose_two]
  have he : (star r).card = Fintype.card V - 1 := by have := star_card r;omega
  exact_mod_cast (by rw [he,twice_choose] :
    2*(Fintype.card V).choose 2 = Fintype.card V * (star r).card)

theorem forced {H : Finset (Sym2 V)} {ε : ℝ} (h : ε < 1) (hs : (unit V).Spans univ H ε) :
    H = full V := by
  apply Subset.antisymm (fun _ he => (mem_edgeFinset (G := (⊤ : SimpleGraph V))).mpr (hs.1 _ he))
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    exact unit_tight (fun _ _ => rfl) h hs ((unit V).G.mem_edgeSet.mp ((mem_edgeFinset (G := (⊤ : SimpleGraph V))).mp he))

theorem star_spans (r : V) {ε : ℝ} (h : 1 ≤ ε) : (unit V).Spans univ (star r) ε := by
  refine ⟨(star_ok r).1,?_⟩
  rintro ⟨x,y⟩ _ p _
  change (unit V).G.Walk x y at p
  cases p with
  | nil => exact (Network.refl _).weaken (by simp [peak])
  | cons a p =>
    apply ((via r _).symm.trans (via r _)).weaken
    have hp := (peak_bound (.cons a p)).2 _ (by exact List.mem_cons_self)
    change (1:ℝ) ≤ _ at hp
    rw [cost_cons]
    have hw := one_le_mul_of_one_le_of_one_le h hp
    change (1:ℝ)+1 ≤ 1 + (unit V).cost p + ε * (unit V).peak (.cons a p)
    linarith [cost_nonneg p]

/-- Exact threshold. With at least three vertices the star is a proper subgraph,
and the input-to-minimum weight ratio is n/2. -/
theorem boundary (r : V) (hn : 3 ≤ Fintype.card V) (ε : ℝ) :
    (unit V).Valid (star r) ∧ (unit V).Connected (star r) ∧
    (∀ T, (unit V).Connected T → (unit V).weight (star r) ≤ (unit V).weight T) ∧
    0 < (unit V).weight (star r) ∧
    2*(unit V).weight (full V) = Fintype.card V * (unit V).weight (star r) ∧
    ((∃ H, (unit V).Spans univ H ε ∧ H ⊂ full V) ↔ 1 ≤ ε) := by
  obtain ⟨hv,hc,hm⟩ := star_ok r
  have hpos : 0 < (unit V).weight (star r) := by
    rw [unit_w]
    exact_mod_cast (show 0 < (star r).card by have := star_card r;omega)
  refine ⟨hv,hc,hm,hpos,full_cost r,?_,?_⟩
  · rintro ⟨H,hh,hs⟩
    exact le_of_not_gt fun h => hs.ne (forced h hh)
  intro h
  refine ⟨star r,star_spans r h,Finset.ssubset_iff_subset_ne.mpr ⟨fun _ he => (mem_edgeFinset (G := (⊤ : SimpleGraph V))).mpr (hv _ he),?_⟩⟩
  intro he
  have hi : 2 < (Fintype.card V : ℝ) := by exact_mod_cast (show 2 < Fintype.card V by omega)
  have hlt := mul_lt_mul_of_pos_right hi hpos
  rw [← full_cost,he] at hlt
  exact lt_irrefl _ hlt

end LocalError.Clique
