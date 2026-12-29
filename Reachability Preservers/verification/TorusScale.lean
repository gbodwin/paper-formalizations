import Forced

namespace ReachabilityPreservers.Torus
open Finset

/-- Lower half of the external Theorem 14, uniform above a fixed threshold.
A allows bounded multiplicative gaps in the available radii. -/
def Families (M R A : ℕ) : Prop :=
  ∀ t : ℕ, R ≤ t → 0 < t → ∃ (r : ℕ) (C : Finset Vec),
    t ≤ r ∧ r ≤ A*t ∧ r^2 ≤ M*C.card^3 ∧
    (∀ c ∈ C, VectorOK r c) ∧ (∀ c ∈ C, ∀ d ∈ C, d ≠ c → dot c d < norm c)

structure Rich (B : ℕ) : Prop where
  pos : 0 < B
  family : ∀ q : ℕ, 0 < q → ∃ C : Finset Vec, C.card = q^2 ∧
    (∀ c ∈ C, VectorOK (B*q^3) c) ∧ (∀ c ∈ C, ∀ d ∈ C, d ≠ c → dot c d < norm c)

variable {M R A B n p s q : ℕ}

theorem Families.rich (f : Families M R A) : Rich ((A+1)*(M+R+1)) := by
  refine ⟨by positivity,?_⟩
  intro q pq
  let b := M+R+1
  have pb : 0 < b := by unfold b;omega
  obtain ⟨r,C,lo,hi,size,vec,strict⟩ := f (b*q^3)
    ((show R ≤ b by unfold b;omega).trans (Nat.le_mul_of_pos_right _ (by positivity))) (by positivity)
  have big : q^2 ≤ C.card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    calc
      _ = (b*q^3)^2 := by ring
      _ ≤ r^2 := by gcongr
      _ ≤ _ := size
      _ ≤ b^2*C.card^3 := Nat.mul_le_mul_right _
        ((show M ≤ b by unfold b;omega).trans (Nat.le_self_pow (by decide) _))
  obtain ⟨D,sub,card⟩ := exists_subset_card_eq big
  refine ⟨D,card,fun c m => ?_,fun c m d k => strict c (sub m) d (sub k)⟩
  have u := vec c (sub m)
  have le : r ≤ (A+1)*b*q^3 := by rw [mul_assoc];exact hi.trans (by gcongr;omega)
  exact {u with radius := u.radius.trans (by gcongr)}

theorem width_bound (hb : 0 < B) (hp : 0 < p)
    (range : n^4*s^6 ≤ p^9) (lo : n*(B*q)^10 ≤ p*s)
    {l : ℕ} (layer : 64*l*p ≤ n*q^2) :
    (4*l*(B*q^3))^2*q^2 ≤ p := by
  have dim : n^2*(B*q)^12 ≤ p^3 := by
    have z := Parabola.dimensions (q := (B*q)^2) range (by rw [← pow_mul];exact lo)
    rwa [← pow_mul] at z
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
  calc
    _ = (4*l*p)^2 * (B^2*q^8) := by ring
    _ ≤ (n*q^2)^2 * (B^2*q^8) := by
      have lt : 4*l*p ≤ n*q^2 := le_trans (by gcongr;decide) layer
      gcongr
    _ = n^2*B^2*q^12 := by ring
    _ ≤ n^2*B^12*q^12 := by gcongr; decide
    _ = n^2*(B*q)^12 := by ring
    _ ≤ p^3 := dim
    _ = _ := by ring

theorem source_bound (hb : 0 < B) (hp : 0 < p)
    (lo : n*(B*q)^10 ≤ p*s) {l : ℕ} (layer : 64*l*p ≤ n*q^2) :
    2*(8*(4*l*(B*q^3))*(B*q^3)*q^2) ≤ s := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = (64*l*p)*(B^2*q^8) := by ring
    _ ≤ (n*q^2)*(B^2*q^8) := by gcongr
    _ = n*B^2*q^10 := by ring
    _ ≤ n*B^10*q^10 := by gcongr; decide
    _ = n*(B*q)^10 := by ring
    _ ≤ p*s := lo
    _ = _ := mul_comm _ _


theorem central (family : Rich B) (hp : 0 < p) (sn : s ≤ n) (cap : p ≤ s*n)
    (range : n^4*s^6 ≤ p^9) (hq : 0 < q) (lo : n*(B*q)^10 ≤ p*s)
    (reg : 64*p ≤ n*q^2) :
    ∃ m, Parabola.Lower n p s m ∧ n*q^2 ≤ 256*m := by
  let l := n*q^2/(64*p)
  let r := B*q^3
  let h := 4*l*r
  let w := p/(h*q^2)
  have hb := family.pos
  have d : 0 < 64*p := by positivity
  have pl : 1 ≤ l := (Nat.le_div_iff_mul_le d).mpr (by simpa using reg)
  have pr : 0 < r := by unfold r;positivity
  have ph : 0 < h := by unfold h;positivity
  have layer : 64*l*p ≤ n*q^2 := by
    rw [show 64*l*p = l*(64*p) by ring]
    exact Nat.div_mul_le_self _ _
  have width : h^2*q^2 ≤ p := width_bound hb hp range lo layer
  have pw : h ≤ w := (Nat.le_div_iff_mul_le (by positivity : 0 < h*q^2)).mpr
    (by rw [← mul_assoc,← sq];exact width)
  have few : h*w*q^2 ≤ p := by
    rw [show h*w*q^2 = w*(h*q^2) by ring]
    exact Nat.div_mul_le_self _ _
  have many : p ≤ 2*(h*w*q^2) := by
    have le : h*q^2 ≤ p := (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) h)).trans width
    exact (Parabola.half_div le (by positivity)).trans (by unfold w;exact le_of_eq (by ring))
  have src : 2*(8*h*r*q^2) ≤ s := source_bound hb hp lo layer
  have grid : 2*(h*w*(l+1)) ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
    calc
      _ = 2*(l+1)*(h*w*q^2) := by ring
      _ ≤ 64*l*p := Nat.mul_le_mul (by omega) few
      _ ≤ _ := layer
  obtain ⟨C,c,v,t⟩ := family.family q hq
  have a : Data h w l r C := ⟨pl,pr,by unfold h;nlinarith [Nat.mul_pos pl pr],pw,v,t⟩
  refine ⟨_,construction a (by rw [c];omega) (by rw [c];omega) (by rwa [c]) sn cap,?_⟩
  rw [c]
  calc
    _ ≤ 2*l*(64*p) := Parabola.half_div reg d
    _ ≤ 2*(l+1)*(64*(2*(h*w*q^2))) := by gcongr;omega
    _ = _ := by ring

theorem uniform (family : Rich B) (hn : 2 ≤ n) (hp : 1 ≤ p) (hs : 1 ≤ s)
    (sn : s ≤ n) (cap : p ≤ s*n) (range : n^4*s^6 ≤ p^9) :
    ∃ m, Parabola.Lower n p s m ∧ n^4*p*s ≤ (2304*B^2*m)^5 := by
  have hb := family.pos
  obtain ⟨q,lo,hi⟩ := Directions.bracket (n*B^10) 10 (p*s) (by positivity) (by decide)
  rw [mul_assoc,← mul_pow] at lo hi
  have choose : ∃ m, Parabola.Lower n p s m ∧ n*(q+1)^2 ≤ 2304*m := by
    by_cases z : q = 0
    · exact ⟨n-1,Parabola.sparse hn hp hs sn cap,by rw [z];simp;omega⟩
    have hq : 0 < q := Nat.pos_of_ne_zero z
    have scale : n*(q+1)^2 ≤ 4*(n*q^2) := by
      calc
        _ ≤ n*(2*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    by_cases reg : 64*p ≤ n*q^2
    · obtain ⟨m,w,b⟩ := central family hp sn cap range hq lo reg
      exact ⟨m,w,by omega⟩
    · obtain ⟨m,w,b⟩ := Parabola.dense hn sn cap
      exact ⟨m,w,by omega⟩
  obtain ⟨m,w,t⟩ := choose
  refine ⟨m,w,?_⟩
  calc
    _ = n^4*(p*s) := by ring
    _ ≤ n^4*(n*(B*(q+1))^10) := Nat.mul_le_mul_left _ hi.le
    _ = (B^2*(n*(q+1)^2))^5 := by ring
    _ ≤ (B^2*(2304*m))^5 := by gcongr
    _ = _ := by ring

theorem torus_fifteen (f : Families M R A) {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (hp : 1 ≤ p) (hs : 1 ≤ s) (sn : s ≤ Fintype.card V)
    (cap : p ≤ s*Fintype.card V) (range : (Fintype.card V)^4*s^6 ≤ p^9) :
    (Fintype.card V)^4*p*s ≤ (2304*((A+1)*(M+R+1))^2*RP V p s)^5 := by
  obtain ⟨m,w,t⟩ := uniform f.rich hn hp hs sn cap range
  exact t.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (lower_rp (by omega) w)) _)

end ReachabilityPreservers.Torus
