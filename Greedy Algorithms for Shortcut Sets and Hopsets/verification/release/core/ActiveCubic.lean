import DyadicBound

namespace GreedyShortcuts.ChainDistance.Context
open Finset DirectedPaths

private theorem choose_scale (g : ℕ) (hg : 0 < g) :
    ∃ n : ℕ, g < (16*2^n)^3 ∧ (16*2^n)^3 ≤ 2^12*g := by
  have he : ∃ n : ℕ, g < (16*2^n)^3 := by
    refine ⟨g,lt_of_lt_of_le Nat.lt_two_pow_self ?_⟩
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases h : Nat.find he with
  | zero => simp only [pow_zero,mul_one]; omega
  | succ n =>
    have hm : (16*2^n)^3 ≤ g := Nat.le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))
    rw [show (16*2^(n+1))^3 = 8*(16*2^n)^3 by ring]
    omega

private theorem absorb_log (j : ℕ) (hj : 24 ≤ j) :
    2*(32+64*(3*j+4)^2) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    have hh : 2*(32+64*(3*(j+1)+4)^2) ≤ 2*(32+64*(3*j+4)^2)*2 := by
      ring_nf
      omega
    exact hh.trans (Nat.mul_le_mul_right _ ih)

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- The raw gain of a legal insertion controls every important demand
above the cube-root cutoff, even for arbitrary legal prior insertions. -/
theorem active_cubic {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (ht : (s,t) ∈ T.important) (hfar : 2 < T.distance H s t)
    (hscale : Fintype.card V ≤ (T.distance H s t)^3) :
    ∃ e ∈ candidates T.G, (T.distance H s t)^3 ≤
      2^126*(T.potential H - T.potential (insert e H)) := by
  let M := T.distance H s t
  obtain ⟨e,he,he'⟩ := T.progress 2 (by decide) H (fun hs => hfar.not_ge (hs _ ht))
  obtain ⟨b,hb,hbest⟩ := Finset.exists_max_image (candidates T.G)
    (fun f => T.potential H - T.potential (insert f H)) ⟨e,he⟩
  let g := T.potential H - T.potential (insert b H)
  have hc : T.RawCap H g := hbest
  have hg : 0 < g := lt_of_lt_of_le (Nat.sub_pos_of_lt he') (hbest e he)
  refine ⟨b,hb,?_⟩
  change M^3 ≤ 2^126*g
  by_cases hs : M < 2^24
  · exact (Nat.pow_le_pow_left hs.le 3).trans (by omega)
  obtain ⟨n,hn,hn'⟩ := choose_scale g hg
  let j := M.log2
  have hM : M ≠ 0 := by omega
  have hj : 24 ≤ j := (Nat.le_log2 hM).mpr (by omega)
  have hq : Fintype.card V < 2^(3*j+4) := calc
    _ ≤ M^3 := hscale
    _ ≤ (2^(j+1))^3 := Nat.pow_le_pow_left Nat.lt_log2_self.le _
    _ = 2^((j+1)*3) := (pow_mul _ _ _).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt : M < 2^36*(16*2^n)+32+64*(3*j+4)^2 := T.price_bound_dyadic hH hc ht n _ hn hq
  have hsmall : 2*(32+64*(3*j+4)^2) ≤ M := (absorb_log j hj).trans (Nat.log2_self_le hM)
  have hbound : M ≤ 2^37*(16*2^n) := by omega
  calc
    _ ≤ (2^37*(16*2^n))^3 := Nat.pow_le_pow_left hbound 3
    _ = (2^37)^3*(16*2^n)^3 := mul_pow _ _ _
    _ ≤ (2^37)^3*(2^12*g) := Nat.mul_le_mul_left _ hn'
    _ ≤ _ := by omega

theorem active_candidate (D : ℕ) (hD : 2 ≤ D) (hN : Fintype.card V ≤ (D+1)^3)
    (H : Finset (V × V)) (hH : H ⊆ candidates T.G) (p : V × V) (hp : p ∈ T.important)
    (hfar : D < T.distance H p.1 p.2) :
    ∃ e ∈ candidates T.G, (T.distance H p.1 p.2)^3 ≤
      2^126*(T.potential H - T.potential (insert e H)) :=
  T.active_cubic hH hp (hD.trans_lt hfar) (hN.trans (Nat.pow_le_pow_left hfar 3))

theorem active_phase (D L steps : ℕ) (hD : 2 ≤ D) (hN : Fintype.card V ≤ (D+1)^3)
    (H : ℕ → Finset (V × V)) (hs : T.stopped L (H 0))
    (hlegal : ∀ i < steps, H i ⊆ candidates T.G)
    (hbest : ∀ i < steps, ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hlive : ∀ i < steps, ¬ T.stopped (max D (L/2)) (H i)) :
    steps*L^3 ≤ 2^129*T.important.card*L := by
  apply T.phase_budget_of_candidate H L _ _ steps hs hbest
  intro i hi
  have h := hlive i hi
  simp only [stopped,not_forall,not_le] at h
  obtain ⟨p,hp,hfar⟩ := h
  obtain ⟨e,he,hg⟩ := T.active_candidate D hD hN _ (hlegal i hi) p hp (by omega)
  refine ⟨e,he,?_⟩
  calc
    _ ≤ (2*T.distance (H i) p.1 p.2)^3 := Nat.pow_le_pow_left (by omega) 3
    _ = 2^3*(T.distance (H i) p.1 p.2)^3 := mul_pow _ _ _
    _ ≤ _ := (Nat.mul_le_mul_left (2^3) hg).trans_eq (by ring)

theorem active_output (D : ℕ) (hD : 2 ≤ D) (hN : Fintype.card V ≤ (D+1)^3) :
    (T.output D hD).card ≤ 2*(2^126*T.important.card/D^2+1) :=
  (T.algorithm D hD).final_card_of_stopped_at _
    (T.stopped_after_original_cubic_budget D hD _ (by decide) (T.active_candidate D hD hN))

end GreedyShortcuts.ChainDistance.Context
