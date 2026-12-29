import FixedStretch.Numeric
namespace FixedStretch.Transfer
open Grouping

theorem eventually_size (h : ℕ) (hh : 0 < h) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ (8*coeff (h^4))^3 ≤ size n ∧
      ∀ u : ℕ, 0 < u → u ≤ h →
      width (u^20)*u^20 + width n*(2*h^4)*u^20*u^20 ≤ width n^2 ∧
      let r := u^12
      let c := coeff (h^4)
      let g := peak r c
      g ≤ size n ∧ ∃ d J : ℕ, 0 < d ∧ cap n u*g ≤ n*d ∧
        d*u^20 + 2^J*width n^2*J < J*(r*(r*level n c r)) ∧ 2^J*width n^2 ≤ size n := by
  let c := coeff (h^4)
  let g₀ := peak (h^12) c
  let Q := 1048576*h^10*g₀
  let J := c*(Q*h^20+2)
  let R := width (h^20)*h^20 + 2*h^4*h^20*h^20
  let M := (8*c)^3+g₀+1
  have hc : 0 < c := by
    have hs : 0 < setup := by decide
    unfold c coeff
    positivity
  have hg : 0 < g₀ := by unfold g₀ peak;omega
  have hj : 0 < J := by unfold J;positivity
  obtain ⟨L,hL⟩ := tiny (2^J*J) 4
  refine ⟨L+M^2+2^R,?_⟩
  intro n hn
  have hn' : L+M^2 ≤ n := le_trans (Nat.le_add_right _ _) hn
  obtain ⟨hp,ht⟩ := hL n (by omega)
  have hM : M ≤ size n := (Nat.le_sqrt.mpr (by rw [← sq];omega : M*M ≤ n)).trans (Nat.le_succ _)
  have hw : R ≤ width n := (Nat.le_log_of_pow_le (by decide) (by omega : 2^R ≤ n)).trans
    (Nat.le_succ _)
  have hs : 0 < size n := by unfold size;omega
  refine ⟨hp,by change (8*c)^3 ≤ _;unfold M at hM; omega,?_⟩
  intro u hu huh
  have gw : peak (u^12) c ≤ g₀ := by unfold g₀ peak;gcongr
  have h₁ : width (u^20)*u^20 + width n*(2*h^4)*u^20*u^20 ≤ width n^2 := by
    have he : width (u^20) ≤ width (h^20) :=
      Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left huh 20))
    have he' : 1 ≤ width n := by unfold width;omega
    calc
      _ ≤ width (h^20)*h^20 + width n*(2*h^4)*h^20*h^20 := by gcongr
      _ ≤ R*width n := by unfold R; nlinarith only [Nat.mul_le_mul_left (width (h^20)*h^20) he']
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hw
  have ht' : 2^J*width n^2*J ≤ size n := by
    apply le_trans _ (Nat.le_succ n.sqrt)
    apply Nat.le_sqrt.mpr
    apply le_trans _ ht.le
    have hh' : 0 < 2^J*J := by positivity
    calc
      _ = (2^J*J)^2*width n^4 := by ring
      _ ≤ (2^J*J)^4*width n^4 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hh' (by decide))
      _ = _ := by simp only [mul_pow]
  refine ⟨h₁,gw.trans (by unfold M at hM;omega),Q*size n,J,
    by unfold Q;positivity,?_,?_,(Nat.le_mul_of_pos_right _ hj).trans ht'⟩
  · calc
      _ ≤ cap n h*g₀ := Nat.mul_le_mul (by unfold cap;gcongr) gw
      _ = _ := by unfold Q cap size grid;ring
  · have hh' := lower_level n c (u^12) hc (by positivity)
    calc
      _ ≤ Q*size n*h^20 + size n := Nat.add_le_add (by gcongr) ht'
      _ < (Q*h^20+2)*size n := by nlinarith
      _ ≤ (Q*h^20+2)*(c*(u^12*(u^12*level n c (u^12)))) := Nat.mul_le_mul_left _ hh'
      _ = _ := by unfold J c;ring

theorem eventually_band :
    ∃ H : ℕ, ∀ h ≥ H, 0 < h ∧ ∀ u : ℕ, h ≤ u^10 →
      0 < u ∧ 1+128*setup ≤ u ∧ width (u^12)*u^11*(8*setup) ≤ u^12 ∧
      width (u^20)^4 ≤ u := by
  obtain ⟨L,hL⟩ := tiny (8*setup) 12
  obtain ⟨M,hM⟩ := tiny 1 80
  let Z := 1+128*setup+L+M
  refine ⟨Z^10+1,?_⟩
  intro h hh
  refine ⟨by omega,?_⟩
  intro u hu
  have hz : Z < u := lt_of_not_ge fun h' => by have := Nat.pow_le_pow_left h' 10; omega
  unfold Z at hz
  obtain ⟨_,ht⟩ := hL (u^12) ((show L ≤ u by omega).trans (Nat.le_self_pow (by decide) _))
  obtain ⟨_,ht'⟩ := hM (u^20) ((show M ≤ u by omega).trans (Nat.le_self_pow (by decide) _))
  rw [one_mul,show 80=4*20 by decide,pow_mul] at ht'
  have hx := (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp ht.le
  refine ⟨by omega,by omega,?_,(Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp ht'.le⟩
  exact (le_of_eq (by ring : _ = 8*setup*width (u^12)*u^11)).trans
    ((Nat.mul_le_mul_right _ hx).trans_eq (by ring))
end FixedStretch.Transfer
