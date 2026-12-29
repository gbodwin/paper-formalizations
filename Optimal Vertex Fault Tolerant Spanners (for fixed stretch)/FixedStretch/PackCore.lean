import FixedStretch.Lights
namespace FixedStretch.Transfer
open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
attribute [local instance] Classical.propDecidable
def startDensity : ℕ := 262144

theorem count_core {P U : Finset (Point X)} {A W : Finset X} {S : Finset (Panel X)}
    {B D g : ℕ} (hn : 0 < Fintype.card X)
    (hs : U ⊆ A ×ˢ W) (hm : P.card ≤ 8*U.card)
    (mx : boxes U (rows S B) (cols S B) ⊆ S)
    (hr : ∀ y ∈ U, (U.filter fun z => z.1 = y.1 ∧ rows S B y z).card ≤ g)
    (hc : ∀ y ∈ U, (U.filter fun z => z.2 = y.2 ∧ cols S B y z).card ≤ g)
    (hd : D*(Fintype.card X)^4 ≤ P.card^3)
    (h₁ : 16*A.card*g ≤ P.card) (h₂ : 512*A.card*W.card^2*g ≤ P.card^2) :
    P.card*D ≤ startDensity*S.card := by
  let n := Fintype.card X
  have hq := supersaturation A W U hs _ _ g hr hc
    (by nlinarith only [h₁,hm]) (by nlinarith only [h₂,Nat.pow_le_pow_left hm 2])
  have ha : A.card ≤ n := card_le_univ _
  have hw : W.card ≤ n := card_le_univ _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^4 by unfold n; positivity)
  calc
    _ = P.card * (D*n^4) := by ring
    _ ≤ P.card * P.card^3 := Nat.mul_le_mul_left _ hd
    _ = P.card^4 := by ring
    _ ≤ (8*U.card)^4 := Nat.pow_le_pow_left hm _
    _ = 8^4 * U.card^4 := mul_pow _ _ _
    _ ≤ 8^4 * (8*A.card^2*W.card^2*(boxes U (rows S B) (cols S B)).card) :=
      Nat.mul_le_mul_left _ hq
    _ ≤ 8^4 * (8*n^2*n^2*S.card) := by gcongr
    _ ≤ _ := by unfold startDensity; nlinarith only [Nat.zero_le (n^4*S.card)]

theorem density {P Q : Finset (Point X)} {S : Finset (Panel X)}
    {B D g T t : ℕ} (n : ℕ) (en : Fintype.card X = n) (hn : 0 < n)
    (hp : Q ⊆ P) (hs : S ⊆ full P)
    (mx : ∀ U ⊆ Q, boxes U (rows S B) (cols S B) ⊆ S)
    (hr : ∀ U : Finset (Point X), ∀ y ∈ U,
      (U.filter fun z => z.1 = y.1 ∧ rows S B y z).card ≤ g)
    (hc : ∀ U : Finset (Point X), ∀ y ∈ U,
      (U.filter fun z => z.2 = y.2 ∧ cols S B y z).card ≤ g)
    (hd : D*n^4 ≤ P.card^3) (hm : P.card ≤ 2*Q.card)
    (hl : 1024*grid n ≤ P.card) (hT : 512*n^3*T ≤ P.card^2)
    (h : g ≤ T ∨ (¬PatchIn P T t ∧ g ≤ n.sqrt+1 ∧
      ∃ d J : ℕ, 0 < d ∧ P.card*g ≤ n*d ∧ d*T+2^J*t*J < J*B ∧ 2^J*t ≤ n.sqrt+1)) :
    P.card*D ≤ startDensity*S.card := by
  subst n
  let n := Fintype.card X
  have hm' : P.card ≤ n^2 := by simpa [n,sq] using card_le_univ P
  have h₁ : 16*n*T ≤ P.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by unfold n; positivity)
    have he := Nat.mul_le_mul_left P.card hm'
    nlinarith only [he,hT,Nat.zero_le (n^3*T)]
  have easy (U : Finset (Point X)) (hsu : U ⊆ Q) (hm₁ : P.card ≤ 8*U.card)
      (r : ∀ y ∈ U, (U.filter fun z => z.1 = y.1 ∧ rows S B y z).card ≤ T)
      (c : ∀ y ∈ U, (U.filter fun z => z.2 = y.2 ∧ cols S B y z).card ≤ T) :
      P.card*D ≤ startDensity*S.card := by
    apply count_core (A := univ) (W := univ) hn (by simp) hm₁ (mx U hsu) r c hd
    · rw [card_univ]; exact h₁
    · rw [card_univ]; exact (le_of_eq (by ring)).trans hT
  rcases h with hg|⟨hno,hg,d,J,hpos,hscale,hJ,hk⟩
  · exact easy Q (Subset.refl _) (by omega) (fun y hy => (hr Q y hy).trans hg)
      (fun y hy => (hc Q y hy).trans hg)
  have small (b) : (hub P b d).card*g ≤ n := by
    have hb : (hub P b d).card*d ≤ P.card := scale_count P (axis b) univ d
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ hb).trans hscale
  have h₂ : 512*n^3 ≤ P.card^2 := by
    nlinarith only [(grid_size hn).1,Nat.pow_le_pow_left hl 2,Nat.zero_le (n^3)]
  have h₃ : 16*n*g ≤ P.card := by
    unfold grid at hl
    exact (le_trans (Nat.mul_le_mul_left _ hg) (by nlinarith only [hl,Nat.zero_le (n*(n.sqrt+1))]))
  let F (b) := Q.filter fun e => axis b e ∈ hub P b d
  have hsub (b) : F b ⊆ Q := filter_subset _ _
  have low (b) : 8*(F b).card < P.card ∨ P.card*D ≤ startDensity*S.card := by
    by_cases he : P.card ≤ 8*(F b).card
    · right
      have hh := small b
      cases b
      · refine count_core (A := hub P false d) (W := univ) hn
          (fun e h' => mem_product.mpr ⟨(mem_filter.mp h').2,mem_univ _⟩)
          he (mx _ (hsub _)) (hr _) (hc _) hd ?_ ?_
        · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_univ _))).trans h₃
        · rw [card_univ]
          exact le_trans (le_of_eq (by ring : _ = 512*((hub P false d).card*g)*n^2))
            ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)).trans ((le_of_eq (by ring)).trans h₂))
      · refine count_core (A := univ) (W := hub P true d) hn
          (fun e h' => mem_product.mpr ⟨mem_univ _,(mem_filter.mp h').2⟩)
          he (mx _ (hsub _)) (hr _) (hc _) hd ?_ ?_
        · rw [card_univ]; exact h₃
        · rw [card_univ]
          have ht := Nat.mul_le_mul (card_le_univ (hub P true d)) hh
          exact le_trans (le_of_eq (by ring : _ = 512*n*((hub P true d).card*((hub P true d).card*g))))
            ((Nat.mul_le_mul_left _ ht).trans ((le_of_eq (by unfold n;ring)).trans h₂))
    exact Or.inl (lt_of_not_ge he)
  rcases low false with ha|ha
  case inr => exact ha
  rcases low true with hb|hb
  case inr => exact hb
  let R (b) := waste P Q b S B T d
  have loss (b) : (R b).card ≤ (F b).card + grid n := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun x _ => (over_bound hs hno hJ b x).trans hk)).trans_eq
      (by simp [grid,n])
  let U := Q \ (R true ∪ R false)
  have sub : U ⊆ Q := sdiff_subset
  have hu : P.card ≤ 8*U.card := by
    have e := card_le_card (show Q ⊆ U ∪ (R true ∪ R false) by unfold U; grind)
    have a := card_union_le U (R true ∪ R false)
    have c := card_union_le (R true) (R false)
    have l := loss true
    have l' := loss false
    unfold n at l l'
    omega
  refine easy U sub hu ?_ ?_
  · intro y hy
    have h' := light hp y (hp (sub hy)) (show y ∉ R true from
      fun h' => (mem_sdiff.mp hy).2 (mem_union_left _ h')) (sub hy)
    exact (card_le_card (filter_subset_filter _ sub)).trans h'
  intro y hy
  have h' := light hp y (hp (sub hy)) (show y ∉ R false from
    fun h' => (mem_sdiff.mp hy).2 (mem_union_right _ h')) (sub hy)
  exact (card_le_card (filter_subset_filter _ sub)).trans h'
end FixedStretch.Transfer
