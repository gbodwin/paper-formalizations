import LocalError.LightCap
namespace LocalError.Lamp
open SimpleGraph Finset Network Finish Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V}
  {T I : Edges V} {β : ℝ} {vs : List V} {w : Sym2 V → ℚ} {c ε : ℚ}

omit [Fintype V] in
theorem zero_case (ht : N.Connected T) (hz : N.weight T = 0) (hi : N.Valid I) :
    N.weight I = 0 := by
  have eq (x y : V) : x = y := by
    obtain ⟨p,hp⟩ := ht x y
    obtain ⟨q,_,hu⟩ := bypass_route p hp
    rw [hz] at hu
    cases q with
    | nil => rfl
    | @cons x u y a r =>
      rw [cost_cons] at hu
      exact (not_lt_of_ge hu (add_pos_of_pos_of_nonneg (N.pos _) (cost_nonneg r))).elim
  have he : I = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    induction e using Sym2.ind with
    | _ x y => exact (N.G.mem_edgeSet.mp (hi _ h)).ne (eq x y)
  simp [he,Network.weight]
private theorem arithmetic {M S a g d w I X L : ℝ} (hm : 0 ≤ M) (hs : 1 ≤ S)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d) (hl : 0 ≤ L)
    (hI : I ≤ (1+S)*M) (hsz : M ≤ d*g*S)
    (hx : 0 ≤ X) (hub : X ≤ 3*M)
    (h : a*(d*g)*w ≤ a*(d*g)*I + 3*X^2*L) :
    w ≤ (2 + 27*L/a)*S*M := by
  have h1 : I ≤ 2*S*M := hI.trans (mul_le_mul_of_nonneg_right (by linarith) hm)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a*(d*g) by positivity)
  have h3 := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hx (by positivity : 0 ≤ 3*M)).mpr hub) hl
  have h4 := mul_le_mul_of_nonneg_right hsz (show 0 ≤ M*L by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < a*(d*g) by positivity)
  calc
    _ ≤ a*(d*g)*(2*S*M) + 27*(d*g*S)*(M*L) := by linarith
    _ = _ := by field_simp

variable [DecidableRel N.G.Adj] [Nonempty V]
def tol (b ε : ℚ) := 4*b + min 4 ε

noncomputable def linear (ε : ℝ) := 2 + 27*((4:ℝ)+1)/radius ε

theorem linear_pos {e : ℝ} (h : 0 < e) : 0 < linear e := by
  have := radius_pos h
  unfold linear
  positivity

theorem estimate (hvs : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (ht : N.Connected T) (he : 0 < (ε:ℝ)) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (d S : ℕ) (hd : 0 < d) (hs : 1 ≤ S) (hn : Fintype.card V ≤ d*S)
    (b : ℚ) (eb : (b:ℝ) = β)
    (L : ℕ) (hl : L = Network.depth ε ∨ (β = 0 ∧ L = 4))
    (seed : ∀ g : ℝ, 0 ≤ g → Fintype.card V*g = N.weight T →
      N.Valid I ∧ T ⊆ I ∧ N.weight I ≤ (1+(S:ℝ))*N.weight T ∧
        N.Rich I (N.mass T g) (N.weight T) (d*g) β) :
    let K := (phase N.G vs w (tol b ε) I).result.output.edges
    N.Spans univ K (4*β+(ε:ℝ)) ∧ N.weight K ≤ (2+27*((L:ℝ)+1)/radius ε) * S * N.weight T := by
  have hM := N.weight_nn T
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let g := N.weight T / (Fintype.card V : ℝ)
  have hg : 0 ≤ g := div_nonneg hM hn'.le
  have eq : (Fintype.card V:ℝ)*g = N.weight T := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨hi,inc,hI,hr⟩ := seed g hg eq
  have ha := radius_pos he
  have ha' : radius ε ≤ 1 := min_le_left _ _
  have hL : (8:ℝ) ≤ Network.depth ε * (2*radius ε) := by
    have h : (4:ℝ) ≤ Network.depth ε * radius ε := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    linarith
  have bound : 8 ≤ (L:ℝ)*(2*radius ε) ∨ (β = 0 ∧ L = 4) :=
    by rcases hl with h|h;exact Or.inl (h.symm ▸ hL);exact Or.inr h
  have hc : (tol b ε:ℝ) = 4*β+4*radius ε := by
    unfold tol radius
    rw [Rat.cast_add,Rat.cast_mul,eb,Rat.cast_min]
    norm_num
    by_cases h : (ε:ℝ) ≤ 4
    · rw [min_eq_right h,min_eq_right (by linarith : (ε:ℝ)/4 ≤ 1)];ring
    rw [min_eq_left (le_of_not_ge h),min_eq_left (by linarith : 1 ≤ (ε:ℝ)/4)];ring
  obtain ⟨hK,hcost⟩ := phase_spec hvs hw ht inc hi hr hg (by positivity) hb hb' ha.le ha' bound hc
  refine ⟨hK.relax (by linarith [show radius ε ≤ (ε:ℝ)/4 from min_le_right _ _]),?_⟩
  by_cases hz : N.weight T = 0
  · rw [zero_case ht hz hK.1,hz,mul_zero]
  have hp : 0 < N.weight T := lt_of_le_of_ne hM (Ne.symm hz)
  have hg' : 0 < g := div_pos hp hn'
  have hub := N.mass_total T g
  rw [eq] at hub
  apply arithmetic (X := ∑ x, N.mass T g x) (I := N.weight I) (d := (d:ℝ)) (g := g)
    hM (by exact_mod_cast hs) ha hg' (by positivity) (by positivity) hI
  · calc
      _ = (Fintype.card V:ℝ)*g := eq.symm
      _ ≤ ((d:ℝ)*S)*g := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hg
      _ = _ := by ring
  · exact sum_nonneg (fun x _ => hg.trans (N.mass_ge T g x))
  · linarith
  · exact hcost

end LocalError.Lamp
