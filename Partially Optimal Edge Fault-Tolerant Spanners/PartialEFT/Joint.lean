import PartialEFT.Regular

namespace PartialEFT.Incidence
open Finset Graph
variable {L R E : Type} [Fintype L] [Fintype R] [Fintype E] {q c f : ℕ}

/-- Additional size directions in the original geometric input.
Unused by the spanner argument itself. -/
structure FullData (I : Incidence L R E) (q c : ℕ) : Prop extends I.Data q c where
  linesLower : q^10 ≤ Fintype.card R
  degreeUpper : ∀ x : L, ∀ S : Finset E, (∀ e ∈ S, I.point e = x) → S.card ≤ c*q
  lineSize : ∀ y : R, ∃ S : Finset E, (∀ e, e ∈ S ↔ I.line e = y) ∧
    q^2 ≤ S.card ∧ S.card ≤ c*q^2

theorem fullB3 {I : Incidence L R E} (h : I.FullData q c) :
    I.Girth16 ∧
    (q^11 ≤ Fintype.card L ∧ Fintype.card L ≤ c*q^11) ∧
    (q^10 ≤ Fintype.card R ∧ Fintype.card R ≤ c*q^10) ∧
    (q^12 ≤ Fintype.card E ∧ Fintype.card E ≤ c^2*q^12) := by
  classical
  obtain ⟨g,l⟩ := corollaryB3 h.toData
  refine ⟨g,⟨h.points,h.points'⟩,⟨h.linesLower,h.lines⟩,l,?_⟩
  calc
    Fintype.card E = ∑ x : L, (univ.filter (fun e => I.point e = x)).card := by
      rw [sum_card_fiberwise_eq_card_filter univ univ I.point]; simp
    _ ≤ ∑ _x : L, c*q := sum_le_sum fun x _ => h.degreeUpper x _ fun _ he =>
      (mem_filter.mp he).2
    _ = Fintype.card L * (c*q) := by simp
    _ ≤ c*q^11 * (c*q) := Nat.mul_le_mul_right _ h.points'
    _ = _ := by ring

/-- Both lower terms for the same graph, with the linear term in the
feasible range f ≤ N. The first term persists for arbitrary f ≥ q. -/
def Joint (V E : Type) [Fintype V] [Fintype E] [LinearOrder E] (G : Graph V E)
    (c f t : ℕ) :=
  t ≤ Fintype.card V ∧ Fintype.card V ≤ 2*c*f^11 ∧
  ∀ H : Finset E, G.EFT (fun _ => 1) univ H f 13 →
    H = univ ∧ f^3 * (Fintype.card V)^8 ≤ 4^3*(2*c)^8*H.card^7 ∧
      (f ≤ Fintype.card V → f*Fintype.card V ≤ 6*H.card)

theorem selectExact {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] {G : Graph V E}
    {t : ℕ} (ht : 2 ≤ t) (h : Lower V E G c f t) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : LinearOrder E')
      (J : Graph V' E'), Fintype.card V' = Fintype.card V ∧ Joint V' E' J c f t := by
  let N := Fintype.card V
  by_cases ok : f ≤ N → f*N ≤ 6*Fintype.card E
  · refine ⟨V,E,inferInstance,inferInstance,inferInstance,G,rfl,h.1,h.2.1,?_⟩
    intro H eft
    obtain ⟨u,b⟩ := h.2.2 H eft
    exact ⟨u,b,by rw [u,card_univ]; exact ok⟩
  push Not at ok
  obtain ⟨W,F,iw,ifin,io,J,count,all⟩ := linear_term (ht.trans h.1) ok.1
  refine ⟨W,F,iw,ifin,io,J,count,count.symm ▸ h.1,?_,?_⟩
  · rw [count]
    exact h.2.1
  intro H eft
  obtain ⟨u,b⟩ := all 13 H eft
  refine ⟨u,?_,fun _ => by rw [count]; exact b⟩
  have self : G.EFT (fun _ => 1) univ univ f 13 := by
    refine ⟨Subset.refl _,fun _ _ _ _ _ => le_mul_of_one_le_left bot_le ?_⟩
    exact_mod_cast (by decide : 1 ≤ 13)
  have d := (h.2.2 univ self).2
  rw [card_univ] at d
  have le : Fintype.card E ≤ H.card := by
    have := ok.2.trans_le b
    omega
  rw [count]
  exact d.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

theorem select {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] {G : Graph V E}
    {t : ℕ} (ht : 2 ≤ t) (h : Lower V E G c f t) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : LinearOrder E')
      (J : Graph V' E'), Joint V' E' J c f t := by
  obtain ⟨W,F,iw,ifin,io,J,_,m⟩ := selectExact ht h
  exact ⟨W,F,iw,ifin,io,J,m⟩

theorem joint21 (rt : ReeTits c) (t : ℕ) :
    ∃ q, t ≤ q ∧ 0 < q ∧ ∀ f : ℕ, q ≤ f →
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
        (G : Graph V E), Joint V E G c f t := by
  obtain ⟨q,b,hq,all⟩ := theorem21 rt (max t 2)
  refine ⟨q,(le_max_left _ _).trans b,hq,?_⟩
  intro f hf
  obtain ⟨V,E,iv,ie,io,G,h⟩ := all f hf
  obtain ⟨W,F,iw,ifin,il,J,m⟩ := select (le_max_right _ _) h
  exact ⟨W,F,iw,ifin,il,J,(le_max_left _ _).trans m.1,m.2⟩

end PartialEFT.Incidence
