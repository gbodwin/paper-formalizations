import SymGrid
namespace BH.Source
open Finset
open Classical

theorem integer_chain (L M b K n p : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (hl : 2 ≤ L)
    (fit : 4*L*b ≤ M) (enough : p ≤ b*(M/2)) (small : b ≤ L)
    (len : (K+1)*L*M ≤ n) :
    GridFamily n p ((K+1)*L) b false := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  have eq : (family4 M b 1).card = b*(M/2) := by simp [count4]
  have size : (family4 M b 1).card ≤ n^2 := by
    rw [eq]
    apply (Nat.mul_le_mul small (Nat.div_le_self _ _)).trans
    apply (Nat.mul_le_mul_right M (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))).trans
    exact len.trans (by rw [sq];exact Nat.le_mul_of_pos_right n (by omega))
  obtain ⟨w,h,_,_⟩ := graph4 M b m 1 n le_rfl hn fit (family4 M b 1) size (start4 _ _ _ le_rfl)
  have sub : (family4 M b 1).image Prod.fst ⊆ ranks4 1 b := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp hv).1
  have ord := ordered_shifts m 1 w
  have r := unit_ranks w (family4 M b 1) n
  have bas : Basis (grid4 M b (offsets w)) m (shifted m 1 w) (family4 M b 1) b :=
    make_basis (by omega) (by simp;positivity) ord r (loads_of_small ord _ _ _ _ r)
      (fun a ha => rigid4 (h a ha)) (by simpa [ranks4] using card_le_card sub)
  obtain ⟨S,dom,card⟩ := domain4 M b (offsets w)
  exact expand_grid bas (by omega) (nn4 _ _ _ _) dom false (by simp) K n p (Or.inr small) hp
    (by rw [eq];exact enough) (by rw [card];exact len)

theorem small_grid (n p T : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (tp : T ≤ p) (tiny : p ≤ T^3) (fits : 8192*p ≤ n) : ShiftSupply n p T := by
  obtain ⟨a,ha,low,high⟩ := ceiling_pow (p*T) 1 2 (by decide) le_rfl (Nat.mul_pos hp ht)
  rw [mul_one] at low high
  have small : a ≤ 2*p := by
    by_contra! h
    linarith only [high,Nat.mul_le_mul_left p tp,Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)]
  have p2 : p^2 ≤ a^3 := by
    by_contra! h
    linarith only [Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0),
      Nat.mul_le_mul_left (p^3) tiny,Nat.pow_le_pow_left low.le 3]
  let b := p/a+1
  have ba : b*a ≤ p+a := by
    unfold b
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
  have ok : p < b*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have bb : b^2 ≤ 4*a := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ha (n:=2))
    have s := Nat.pow_le_pow_right ha (by decide : 2 ≤ 3)
    have z : 2*p*a ≤ p^2+a^2 := by nlinarith [sq_nonneg ((p:ℤ)-a)]
    linarith only [Nat.pow_le_pow_left ba 2,p2,s,z]
  let L := 2*b
  let M := 512*a
  have hl : 2 ≤ L := by simpa only [mul_one] using Nat.mul_le_mul_left 2 (show 1 ≤ b from Nat.succ_pos _)
  have cap : 4*L*b ≤ M := by unfold L M;linarith only [bb,Nat.zero_le a]
  have enough : p ≤ b*(M/2) := by
    rw [show M/2=256*a by unfold M;omega]
    linarith only [ok,Nat.zero_le p]
  have size : L*M ≤ n := by unfold L M;linarith only [ba,small,fits,Nat.zero_le p]
  obtain ⟨K,len,ub⟩ := copies (show 0 < L*M by unfold M;positivity) size
  have grid := integer_chain L M b K n p hn hp hl cap enough (by unfold L;omega) len
  let H := (K+1)*L
  change n < 2*H*M at ub
  refine ⟨H,b,hl.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)),?_,?_,?_,grid⟩
  · have r := Nat.pow_le_pow_left len 2
    change (H*(512*a))^2 ≤ n^2 at r
    linarith only [r,Nat.mul_le_mul_right (H^2) low.le,Nat.zero_le (p*T*H^2)]
  · unfold M at ub
    linarith only [Nat.pow_le_pow_left ub.le 2,Nat.mul_le_mul_right (H^2) high]
  unfold M at ub
  linarith only [Nat.mul_le_mul_left b ub.le,Nat.mul_le_mul_right H ba,
    Nat.mul_le_mul_right H small,Nat.zero_le (H*p)]

end BH.Source
