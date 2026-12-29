import FixedStretch.Compression
namespace FixedStretch.Rectangle
open Finset

variable {X : Type} [DecidableEq X]

/-- Integer version of the elementary exponential estimate. -/
theorem factor (b l : ℕ) (h : 2*l ≤ b) : (1+b)^l ≤ 2*b^l := by
  have hs : ∀ i : ℕ, (1+b)^i*b ≤ b^i*b + i*(1+b)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have he := Nat.mul_le_mul_right (1+b) ih
      have hp := Nat.pow_le_pow_left (by omega : b ≤ 1+b) i
      rw [pow_succ,pow_succ]
      nlinarith only [he,Nat.mul_le_mul_right b hp,hp,Nat.zero_le ((1+b)^i)]
  by_cases hb : b = 0
  · have hl : l = 0 := by omega
    simp [hl]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hb)
  nlinarith only [hs l,Nat.mul_le_mul_right ((1+b)^l) h]

def small (s : Finset X) (D : ℕ) := s.powerset.filter fun t => D*t.card ≤ s.card
def ratio (r : ℕ) := (2*(4*r))*(4*r)

theorem weighted (s : Finset X) (b D : ℕ) (hb : 0 < b) (hd : 0 < D) :
    (small s D).card * b^(s.card-s.card/D) ≤ (1+b)^s.card := by
  rw [← prod_const (s := s) (1+b),prod_add (fun _ => 1) (fun _ => b)]
  calc
    _ = ∑ _ ∈ small s D, b^(s.card-s.card/D) := by simp
    _ ≤ ∑ t ∈ small s D, (∏ _ ∈ t, (1:ℕ)) * ∏ _ ∈ s \ t, b := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ha,hc⟩ := mem_filter.mp ht
      rw [prod_const,one_pow,one_mul,prod_const,card_sdiff_of_subset (mem_powerset.mp ha)]
      exact Nat.pow_le_pow_right hb (Nat.sub_le_sub_left (Nat.le_div_iff_mul_le hd |>.mpr
        (by rw [mul_comm]; exact hc)) _)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem small_count (s : Finset X) (r : ℕ) (hr : 0 < r) :
    (small s (ratio r)).card ^ (4*r) ≤ 2^(2*s.card) := by
  let b : ℕ := 2^(2*(4*r))
  let L := 4*r
  let n := s.card
  let j := n / ratio r
  have h₀ : j ≤ n := Nat.div_le_self _ _
  have hb : 0 < b := by unfold b; positivity
  have hh : (1+b)^L ≤ 2*b^L := factor b L (le_of_lt Nat.lt_two_pow_self)
  have hj : (2*(4*r))*(j*L) ≤ n := by
    exact (by unfold L; rw [mul_comm j,← mul_assoc]; exact Nat.mul_div_le n (ratio r))
  have ht : b^(j*L) ≤ 2^n := by
    unfold b
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hj
  let S := small s (ratio r)
  have hw : S.card * b^(n-j) ≤ (1+b)^n := weighted s b _ hb (by unfold ratio; positivity)
  have he : S.card^L*b^((n-j)*L) ≤ 2^n*b^(n*L) := by
    calc
      _ = (S.card*b^(n-j))^L := by rw [mul_pow,← pow_mul b (n-j) L]
      _ ≤ ((1+b)^n)^L := Nat.pow_le_pow_left hw _
      _ = ((1+b)^L)^n := by rw [← pow_mul,← pow_mul,mul_comm n]
      _ ≤ (2*b^L)^n := Nat.pow_le_pow_left hh _
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm L]
  rw [show n*L = j*L+(n-j)*L by rw [← add_mul, Nat.add_sub_of_le h₀],pow_add,
    ← mul_assoc (2^n)] at he
  apply (Nat.le_of_mul_le_mul_right he (by positivity)).trans
  simpa [two_mul,pow_add,n] using Nat.mul_le_mul_left (2^n) ht

/-- Greedy coloring, with palette larger than every conflict neighborhood. -/
theorem paint {Y : Type} [DecidableEq Y] (N : Y → Finset Y)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (M : ℕ) (hm : ∀ x, (N x).card < M)
    (T : Finset Y) :
    ∃ c : Y → Fin M, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∈ N y → c x ≠ c y := by
  classical
  by_cases hy : Nonempty Y
  case neg => exact ⟨fun x => False.elim (hy ⟨x⟩),fun x => False.elim (hy ⟨x⟩)⟩
  induction T using Finset.induction_on with
  | empty => exact ⟨fun x => ⟨0,Nat.zero_lt_of_lt (hm x)⟩,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show ((N a).image c).card < (univ : Finset (Fin M)).card by
        rw [card_univ,Fintype.card_fin]; exact lt_of_le_of_lt card_image_le (hm a))
    refine ⟨fun x => if x = a then i else c x,?_⟩
    intro x hx y hy hn hxy
    rcases mem_insert.mp hx with rfl|hx
    · simpa [Ne.symm hn] using (show i ≠ c y from fun h => hi (h.symm ▸ mem_image_of_mem c (sym _ _ hxy)))
    rcases mem_insert.mp hy with rfl|hy
    · simpa [hn] using (show c x ≠ i from fun h => hi (h ▸ mem_image_of_mem c hxy))
    simpa [ne_of_mem_of_not_mem hx ha,ne_of_mem_of_not_mem hy ha] using hc x hx y hy hn hxy

theorem palette (s : Finset X) (r : ℕ) (hr : 0 < r) :
    ∃ c : Finset X → Fin (2^(s.card/r+1)),
    ∀ A ⊆ s, ∀ B ⊆ s, c A = c B → A.card = B.card → A ≠ B →
      s.card < ratio r * (B \ A).card := by
  let M := 2^(s.card/r+1)
  let S := small s (ratio r)
  let N (A : Finset X) := s.powerset.filter fun B =>
    ratio r * (A \ B).card ≤ s.card ∧ ratio r * (B \ A).card ≤ s.card
  have hcard : ∀ A ∈ s.powerset, (N A).card < M := by
    intro A ha
    have hn : (N A).card ≤ (S ×ˢ S).card := by
      apply card_le_card_of_injOn (fun B => (A \ B,B \ A))
      · intro B hB
        obtain ⟨hb,h₁,h₂⟩ := mem_filter.mp hB
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
          (sdiff_subset.trans (mem_powerset.mp ha)),h₁⟩,mem_filter.mpr ⟨mem_powerset.mpr
          (sdiff_subset.trans (mem_powerset.mp hb)),h₂⟩⟩
      · intro B _ C _ he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        ext i
        have hi := Finset.ext_iff.mp h₁ i
        have hj := Finset.ext_iff.mp h₂ i
        simp only [mem_sdiff] at hi hj
        tauto
    rw [card_product,← sq] at hn
    refine lt_of_le_of_lt hn ?_
    apply (Nat.pow_lt_pow_iff_left (show 4*r ≠ 0 by positivity)).mp
    unfold M
    calc
      _ = (S.card^(4*r))^2 := by rw [← pow_mul S.card,← pow_mul S.card,mul_comm 2]
      _ ≤ ((2:ℕ)^(2*s.card))^2 := Nat.pow_le_pow_left (small_count s r hr) _
      _ < _ := by
        rw [← pow_mul 2,← pow_mul 2]
        apply Nat.pow_lt_pow_right (by decide)
        have h := Nat.lt_mul_div_succ s.card hr
        nlinarith
  let adj (A : Finset X) := if A ⊆ s then N A else ∅
  have sym : ∀ A B, A ∈ adj B → B ∈ adj A := by
    intro A B h
    unfold adj at *
    split at h
    · rename_i hb
      obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp h
      rw [ite_eq_left (mem_powerset.mp ha)]
      exact mem_filter.mpr ⟨mem_powerset.mpr hb,h₂,h₁⟩
    · simp at h
  have hm : ∀ A, (adj A).card < M := by
    intro A
    unfold adj
    split
    · exact hcard A (mem_powerset.mpr (by assumption))
    · simp [M]
  obtain ⟨c,hc⟩ := paint adj sym M hm s.powerset
  refine ⟨c,?_⟩
  intro A ha B hb he hs hn
  by_contra! h
  apply hc A (mem_powerset.mpr ha) B (mem_powerset.mpr hb) hn _ he
  unfold adj
  rw [ite_eq_left hb]
  exact mem_filter.mpr ⟨mem_powerset.mpr ha,h,by rw [card_sdiff_comm hs]; exact h⟩

end FixedStretch.Rectangle
