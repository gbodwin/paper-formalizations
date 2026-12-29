import RoundChord
namespace BH.Source
open Finset
open Classical

theorem one_rank_chain (R k K n p : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (x y : ℕ → ℝ) (r : ℝ) (h : ConvexData k r x y) (hR : 0 < R)
    (safe : 16*r^3/(k+2:ℝ) ≤ R/8) (enough : p ≤ (2*R/3+1-(R+2)/3)^2)
    (len : (K+1)*2*R^2 ≤ n) :
    GridFamily n p ((K+1)*2) 1 true := by
  let I := ({0} : Finset ℕ) ×ˢ seeds5 R
  have eq : I.card = (2*R/3+1-(R+2)/3)^2 := by
    have c := count5 R 0
    rw [family5,card_product,card_range] at c
    unfold I
    rw [card_product,card_singleton,one_mul]
    omega
  have size : I.card ≤ n^2 := by
    rw [eq]
    have rs := (Nat.le_mul_of_pos_left (R^2) (by positivity : 0 < (K+1)*2)).trans len
    apply (Nat.pow_le_pow_left (show 2*R/3+1-(R+2)/3 ≤ R by omega) 2).trans
    exact rs.trans (by rw [sq];exact Nat.le_mul_of_pos_right n (by omega))
  have one (a : Label) (ha : a ∈ I) : a.1 = 0 := mem_singleton.mp (mem_product.mp ha).1
  have sub : I ⊆ family5 R k := by
    intro a ha
    exact mem_product.mpr ⟨mem_range.mpr (by rw [one a ha];omega),(mem_product.mp ha).2⟩
  obtain ⟨w,U,_,_⟩ := graph5 1 k n hn x y r R h (by exact_mod_cast hR)
    (by simpa using safe) I size (fun a ha => start5 R k a (sub ha))
  have ord := ordered_chords x y (fun i hi => (adjacent h i hi).2) w
  have reg : Regular (chordSteps 1 k x y w) (1+1) n 0 I := by
    intro a ha b hb lt
    rw [one a ha,one b hb] at lt
    exact False.elim (lt_irrefl _ lt)
  have rank : I.image Prod.fst ⊆ {0} := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_singleton.mpr (one v hv)
  have bas : Basis (grid5 R x y (fun i => indexAt 1 k i w)) 1 (chordSteps 1 k x y w) I 1 :=
    make_basis le_rfl (by simp) ord reg (loads_of_small ord _ _ _ _ reg)
      (fun a ha => rigid5 (R:=R) (U a ha).1) (by simpa using card_le_card rank)
  obtain ⟨S,dom,card⟩ := domain5 R x y (fun i => indexAt 1 k i w)
  exact expand_grid bas le_rfl (fun _ _ _ e => (zero5 _ _ _ _ _ e).ge)
    dom true (fun _ => zero5 _ _ _ _ _) K n p (Or.inr (by decide)) hp
    (by rw [eq];exact enough) (by rw [card];exact len)


theorem small_chord (n p T A r B : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (ht : 1 ≤ T) (hr : 1 ≤ r) (vectors : Vectors A r)
    (hb : 2048*r^3 ≤ B) (tiny : p ≤ r^8*T^4) (fits : 8*B^2*p*T ≤ n) :
    ChordSupply n p T B := by
  let D := p^3*T^4
  have hd : 1 ≤ D := Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos ht)
  obtain ⟨d,dp,lo,hi⟩ := ceiling_pow D 1 8 (by decide) le_rfl hd
  rw [mul_one] at lo hi
  have bp : 1 ≤ B := by have h : 1 ≤ r^3 := Nat.pow_pos hr;omega
  let R := B*d
  have rp : 2048*r^3 ≤ R := hb.trans (Nat.le_mul_of_pos_right _ dp)
  have hr' : 2048 ≤ R := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hr)).trans rp
  have low : D ≤ (R^2)^4 := by
    unfold R
    rw [← pow_mul,mul_pow]
    exact lo.le.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos bp))
  have high : (R^2)^4 ≤ B^8*256^3*p^3*T^4 := by
    unfold R
    unfold D at hi
    linarith only [Nat.mul_le_mul_left (B^8) hi,Nat.zero_le (B^8*p^3*T^4)]
  have mass : 16*p ≤ R^2 := by
    have v : p^4 ≤ r^8*d^8 := by
      unfold D at lo
      linarith only [Nat.mul_le_mul_left (p^3) tiny,Nat.mul_le_mul_left (r^8) lo.le]
    have u : p ≤ r^2*d^2 := by
      by_contra! gt
      linarith only [Nat.pow_lt_pow_left gt (by decide : (4:ℕ)≠0),v]
    have big := Nat.pow_le_pow_right hr (by decide : 1 ≤ 3)
    rw [pow_one] at big
    have hs : 4*r ≤ B := by omega
    unfold R
    linarith only [u,Nat.mul_le_mul_right (d^2) (Nat.pow_le_pow_left hs 2)]
  have count : p ≤ (2*R/3+1-(R+2)/3)^2 := by
    have upper : R ≤ 4*(2*R/3+1-(R+2)/3) := by omega
    linarith only [mass,Nat.pow_le_pow_left upper 2]
  have size : 2*R^2 ≤ n := by
    have u : d^2 ≤ 4*p*T := by
      by_contra! gt
      unfold D at hi
      linarith only [Nat.pow_lt_pow_left gt (by decide : (4:ℕ)≠0),hi,
        Nat.mul_le_mul_right (p^3*T^4) hp]
    unfold R
    linarith only [Nat.mul_le_mul_left (B^2) u,fits]
  obtain ⟨k,x,y,h,_,_⟩ := vectors r le_rfl
  have safe : 16*(r:ℝ)^3/(k+2:ℝ) ≤ R/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h' : (2048:ℝ)*r^3 ≤ R := by exact_mod_cast rp
    linarith only [h',show (0:ℝ) ≤ R*k by positivity,show (0:ℝ) ≤ r^3 by positivity]
  obtain ⟨K,len,ub⟩ := copies (L:=2) (M:=R^2) (by positivity) size
  have grid := one_rank_chain R k K n p hn hp x y r h (by omega) safe count len
  let H := (K+1)*2
  refine ⟨H,1,Nat.le_mul_of_pos_left _ (Nat.succ_pos K),?_,?_,grid⟩
  · change H*R^2 ≤ n at len
    unfold D at low
    linarith only [Nat.pow_le_pow_left len 4,Nat.mul_le_mul_right (H^4) low]
  change n < 2*H*R^2 at ub
  linarith only [Nat.pow_le_pow_left ub.le 4,Nat.mul_le_mul_right (16*H^4) high]

end BH.Source
