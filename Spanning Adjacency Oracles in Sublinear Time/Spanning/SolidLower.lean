import Spanning.SolidCount
import Spanning.SolidReach
import Spanning.WeakLower

namespace Spanning.Lower.Exposure.Connected
open Finset
variable {n b p q C h s l u : ℕ}

theorem ordinary_exists (hp : 5 ≤ h) (sp : 0 < s)
    (odd : h = 2*l+1) (sq : s*s = 2*u+1) (up : 0 < u) :
    (ordinary (Fin (2*h)) s).Nonempty := by
  let a : PortPair (Fin (2*h)) s := (⟨0,by omega⟩,⟨0,sp⟩,⟨0,sp⟩)
  let r : PortPair (Fin (2*h)) s := (⟨1,by omega⟩,⟨0,sp⟩,⟨0,sp⟩)
  have diff : a.1 ≠ r.1 := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have live := law_live (Fintype.card_fin (2*h)) odd sq up diff false
  rw [← slice (Fintype.card_fin (2*h))] at live
  obtain ⟨w,m⟩ := live
  exact ⟨w,(mem_filter.mp m).1⟩

theorem spare (L : Layout n b (Fin (2*h)) s) (space : b*(4*h*s) < n) :
    ∃ r : Vertex n, ∀ z, L.label z ≠ r := by
  by_contra! full
  have onto : Function.Surjective L.label := full
  have d := Fintype.card_le_of_surjective L.label onto
  simp only [Vertex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at d
  linarith

theorem finite (P : Scheme n p q)
    (ok : ∀ I : Input n, (∀ x y, Reach I.graph x y) →
      2*P.coins.card ≤ 3*(wins P I (C*n) false).card)
    (big : s = 192*C+97) (large : 96*height s q*s ≤ n) :
    n ≤ 96*height s q*s*(2*p) := by
  let h := height s q
  let t := q*(s*s)
  let l := (24*t+2)*(2*t+3)
  have odd : h = 2*l+1 := rfl
  have hp : 5 ≤ h := by unfold h height; nlinarith [Nat.zero_le (q*(s*s))]
  have size : 2*(24*t+1)*(2*t+3)+2*(2*t+3) ≤ h := by rw [odd];unfold l;linarith
  let y := 96*C+48
  let u := 2*y*y+2*y
  have sq : s*s = 2*u+1 := by unfold u y;rw [big];ring
  have up : 0 < u := by unfold u y;omega
  have sp : 0 < s := by omega
  have pos : 0 < 4*h*s := Nat.mul_pos (by omega) sp
  have bound : 4*h*s ≤ n-1 := by
    change 96*h*s ≤ n at large
    have : 96*h*s = 24*(4*h*s) := by ring
    omega
  let b := (n-1)/(4*h*s)
  have bp : 0 < b := (Nat.le_div_iff_mul_le pos).mpr (by simpa using bound)
  have fit : b*(4*h*s) ≤ n-1 := Nat.div_mul_le_self _ _
  obtain ⟨L⟩ := make_layout bp (show 0 < h by omega) sp (fit.trans (Nat.sub_le n 1))
  obtain ⟨r,_⟩ := spare L (by omega)
  let i : Fin s := ⟨0,sp⟩
  have c := (L.joinedBlocks r i h).solid_count P (Fintype.card_fin (2*h)) hp odd sq up
    (ordinary_exists hp sp odd sq up) size (fun X live => ok _ (L.full_connected r i X live))
  simp only [PortPair,Fintype.card_prod,Fintype.card_fin] at c
  have z : C*n ≤ (2*C)*(n-1) := by
    have u' := Nat.mul_le_mul_left C (show n ≤ 2*(n-1) by omega)
    linarith
  have f := fit_count (b := b) (p := p) (C := 2*C) (show 4 ≤ h by omega)
    (show 96*(2*C)+1 ≤ s by omega) bound rfl
    (c.trans (Nat.add_le_add (Nat.mul_le_mul_left 12 z) (le_refl _)))
  change n ≤ 96*h*s*(2*p)
  rw [show 96*h*s*(2*p) = 2*(96*h*s*p) by ring]
  omega

end Spanning.Lower.Exposure.Connected

namespace Spanning.Lower
open Exposure

/-- The connected-input restriction of the ordinary family on PDF page 14. -/
def ConnectedFamily (p q : ℕ → ℕ) :=
  ∃ C d N : ℕ, ∀ n ≥ N, q n ≤ C*(1+Nat.clog 2 n)^d ∧
    ∃ s : Scheme n (p n) (q n), ∀ I : Input n, (∀ x y, Reach I.graph x y) →
      2*s.coins.card ≤ 3*(wins s I (C*n) false).card

theorem connected_lower (p q : ℕ → ℕ) (family : ConnectedFamily p q) (r : ℕ) (rp : 0 < r) :
    ∃ C N : ℕ, ∀ n ≥ N, n^(r-1) ≤ C*(p n)^r := by
  obtain ⟨C,d,N,ok⟩ := family
  let s := 192*C+97
  obtain ⟨M,all⟩ := scale (q := q) (C := C) (d := d) (N := N)
    (fun n h => (ok n h).1) s r
  refine ⟨2^r,M,fun n hn => ?_⟩
  obtain ⟨hn',pos,small⟩ := all n hn
  obtain ⟨P,win⟩ := (ok n hn').2
  have D : 0 < 96*height s (q n)*s :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by have := (height_lower s (q n)).1;omega))
      (by unfold s;omega)
  have e : 96*height s (q n)*s ≤ n := by
    apply le_trans _ small
    simpa only [pow_one] using Nat.pow_le_pow_right D (show 1 ≤ r from rp)
  simpa only [mul_pow,one_mul] using exponent pos rp small (Exposure.Connected.finite P win rfl e)

end Spanning.Lower
