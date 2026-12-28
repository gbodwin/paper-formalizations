import RestorableShortestPaths.CoreWindowScale

/-!
# Edge counts without logarithmic losses

The covering radius can contain a logarithmic factor. Only canonical
parents are published, so the size of those publications is bounded
by the whole overlay independently of the radius. The additional source
sets are charged at their actual sample sizes.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Counting

variable {n σ a r b M N K f bits D j L T : Nat}
  {G : Graph (Fin n)} {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}
  {net : Inputs n} {S R Q : Finset (Fin n)}

theorem Scale.sample (h : Scale n σ a r) (hb : b ≤ a) (hm : M*r^b ≤ 2*n) :
    M ≤ 2*σ*r^(a-b) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := b) h.pos)
  rw [Nat.mul_assoc _ (r^(a-b)),← Nat.pow_add,Nat.sub_add_cancel hb,Nat.mul_assoc]
  exact hm.trans (Nat.mul_le_mul_left _ h.lower)

theorem Scale.source_le (h : Scale n σ a r) (b : Nat) : σ ≤ σ*r^b :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos h.pos)

theorem Scale.stage₂ (h : Scale n S.card 2 r) (hr : R.card*r ≤ 2*n) :
    (S ∪ R).card ≤ 3*units S.card 2 r := by
  have h₁ : R.card ≤ 2*S.card*r := by
    simpa using h.sample (M := R.card) (b := 1) (by decide) (by simpa using hr)
  have h₂ : S.card ≤ S.card*r := by simpa using h.source_le 1
  simp only [units, show 2-1 = 1 from rfl,Nat.pow_one]
  rw [Nat.mul_assoc] at h₁
  exact (Finset.card_union_le _ _).trans (by omega)

theorem Scale.stage₃ (h : Scale n S.card 8 r) (hr : R.card*r^2 ≤ 2*n) :
    (S ∪ R).card ≤ 3*S.card*r^6 := by
  have h₁ := h.sample (b := 2) (by decide) hr
  have h₂ := h.source_le 6
  change R.card ≤ 2*S.card*r^6 at h₁
  rw [Nat.mul_assoc] at h₁ ⊢
  exact (Finset.card_union_le _ _).trans (by omega)

theorem Scale.stage₃_final (h : Scale n S.card 8 r) (hr : R.card*r^2 ≤ 2*n)
    (hq : Q.card*r ≤ 2*n) : ((S ∪ R) ∪ Q).card ≤ 5*units S.card 8 r := by
  have h₁ : Q.card ≤ 2*S.card*r^7 := h.sample (b := 1) (by decide) (by simpa using hq)
  have h₂ := (h.stage₃ hr).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos
    (show 6 ≤ 7 by decide)))
  change _ ≤ 5*(S.card*r^7)
  rw [Nat.mul_assoc] at h₁ h₂
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem overlay_one_size (h : Size 1 n N M)
    (hn : n ≤ σ*r^a) (hs : N ≤ K*σ*r^b) {c C : Nat}
    (hc : a+b = c*2) (hk : K ≤ C^2) :
    M ≤ C*(4*factor 1)*σ*r^c*n := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:Nat) ≠ 0)).mp
  change M^2 ≤ (4*factor 1)^2*n^3*N at h
  calc
    _ ≤ (4*factor 1)^2*n^3*N := h
    _ = (4*factor 1)^2*n^2*n*N := by ring
    _ ≤ (4*factor 1)^2*n^2*(σ*r^a)*(C^2*σ*r^b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn)
       (hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)))
    _ = C^2*(4*factor 1)^2*σ^2*(r^a*r^b)*n^2 := by ring
    _ = _ := by rw [← Nat.pow_add,hc,Nat.pow_mul];ring

private theorem overlay_two_size (h : Size 2 n σ M) (hr : 0 < r) (hn : n ≤ σ*r^8) :
    M ≤ (4*factor 2)*σ*r^7*n := by
  apply (Nat.pow_le_pow_iff_left (by decide : (4:Nat) ≠ 0)).mp
  change M^4 ≤ (4*factor 2)^4*n^7*σ at h
  calc
    _ ≤ (4*factor 2)^4*n^7*σ := h
    _ = (4*factor 2)^4*n^4*n^3*σ := by ring
    _ ≤ (4*factor 2)^4*n^4*(σ*r^8)^3*σ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    _ = ((4*factor 2)*σ*r^6*n)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide)))) _

def edge₂ := 3 + 4*factor 1
def edge₃ := 5 + 2*(4*factor 1) + 4*factor 2

theorem generated_size (hg : Generates G f w ρ) (S : Finset (Fin n)) {k : Nat} (hk : k ≤ f) :
    Size k n S.card (overlay G ρ k S).card := by
  simpa only [Fintype.card_fin] using
    overlay_bound (hg.rpts.lower hk) (hg.stable.lower hk) (hg.consistent.lower hk)
      (hg.setIndexed.lower hk) S

theorem second_size (hg : Generates G f w ρ) (hf : 1 ≤ f) (h : Scale n S.card 2 r)
    (hr : R.card*r ≤ 2*n) :
    (S ∪ R).card*n + (overlay G ρ 1 S).card ≤ edge₂*units S.card 2 r*n := by
  have h₁ := Nat.mul_le_mul_right n (h.stage₂ hr)
  have h₂ := overlay_one_size (generated_size hg S hf) h.lower
    (show S.card ≤ 1*S.card*r^0 by simp) (c := 1) (C := 1) rfl (by decide)
  exact (Nat.add_le_add h₁ h₂).trans (by unfold edge₂ units;norm_num;ring_nf;exact le_rfl)

theorem third_size (hg : Generates G f w ρ) (hf : 2 ≤ f) (h : Scale n S.card 8 r)
    (hr : R.card*r^2 ≤ 2*n) (hq : Q.card*r ≤ 2*n) :
    ((S ∪ R) ∪ Q).card*n + (overlay G ρ 1 (S ∪ R)).card + (overlay G ρ 2 S).card ≤
      edge₃*units S.card 8 r*n := by
  have h₁ := Nat.mul_le_mul_right n (h.stage₃_final hr hq)
  have h₂ := overlay_one_size (generated_size hg (S ∪ R) (show 1 ≤ f by omega)) h.lower
    (h.stage₃ hr) (c := 7) (C := 2) rfl (by decide)
  have h₃ := overlay_two_size (generated_size hg S hf) h.pos h.lower
  apply (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans
  unfold edge₃ units
  apply le_of_eq
  norm_num
  ring

end RestorableShortestPaths.Distributed.Truncated
