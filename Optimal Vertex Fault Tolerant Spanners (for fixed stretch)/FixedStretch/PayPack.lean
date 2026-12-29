import FixedStretch.PackCore
namespace FixedStretch.Transfer
open Finset SimpleGraph Grouping
attribute [local instance] Classical.propDecidable
variable {X : Type} [DecidableEq X] [Fintype X]

def setup := inflate startDensity
def factor := 36*setup
def coeff (f : ℕ) := 32*setup*(f+1)
def peak (r c : ℕ) := 1+2*(r*c)

theorem pack (P : Finset (Point X)) (D B g T t : ℕ) (hn : 0 < Fintype.card X)
    (hB : 0 < B) (_hD : 0 < D) (hfit : D ≤ g*B)
    (hd : D*(Fintype.card X)^4 ≤ P.card^3) (hl : 1024*grid (Fintype.card X) ≤ P.card)
    (hT : 512*(Fintype.card X)^3*T ≤ P.card^2)
    (h : let n := Fintype.card X
         1+2*g ≤ T ∨ (¬PatchIn P T t ∧ 1+2*g ≤ n.sqrt+1 ∧
          ∃ d J : ℕ, 0 < d ∧ P.card*(1+2*g) ≤ n*d ∧ d*T+2^J*t*J < J*B ∧ 2^J*t ≤ n.sqrt+1)) :
    ∃ S ⊆ full P, bounds S D B ∧ P.card*D ≤ startDensity*S.card := by
  obtain ⟨S,hs,hb,mx⟩ := maximal P D B
  refine ⟨S,hs,hb,?_⟩
  by_cases he : P.card ≤ 2*(cool P S D).card
  · refine density _ rfl hn (filter_subset _ _) hs mx ?_ ?_ hd he hl hT h
    · intro U y _
      apply le_trans _ (conflict_degree hb hB hfit U y 3 0 2 1)
      exact card_le_card fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩
    intro U y _
    apply le_trans _ (conflict_degree hb hB hfit U y 3 2 0 1)
    exact card_le_card fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩
  have hle := Nat.mul_le_mul_right D (le_of_not_ge he)
  have hq := cold_bound P S D
  rw [mul_assoc] at hle
  unfold startDensity
  omega

omit [DecidableEq X] [Fintype X] in
theorem class_pay {P : Finset (Point X)} {L m f K z : ℕ}
    (hp : 0 < P.card) (h : ClassCode P f m z (fun _ => True))
    (hle : m*L*z ≤ K*P.card) : Pay P f L K := by
  obtain ⟨c,hc⟩ := h
  refine ⟨m,c,fun H => ?_⟩
  obtain ⟨Z,hs,hz,ok⟩ := hc H
  have hx := hp.trans_le hz
  refine ⟨Z,hs,Nat.pos_of_mul_pos_left hx,?_,
    fun G J hg hj => ok G J hg hj trivial trivial⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_mul_pos_right hx)
  exact hle.trans ((Nat.mul_le_mul_left K hz).trans_eq (by ring))

theorem packed (P : Finset (Point X)) (f r B L K T t : ℕ)
    (hr : 0 < r) (hB : 8 ≤ B) (hl : 0 < L) (hl' : L ≤ P.card)
    (hw : width r*L*(8*setup) ≤ r) (hm : 2*r ≤ P.card) (hk : factor ≤ K)
    (hn : 0 < Fintype.card X)
    (hd : (r*(r*(r*(coeff f*B))))*(Fintype.card X)^4 ≤ P.card^3)
    (hbase : 1024*grid (Fintype.card X) ≤ P.card)
    (hT : 512*(Fintype.card X)^3*T ≤ P.card^2)
    (h : let n := Fintype.card X
         let g := peak r (coeff f)
         g ≤ T ∨ (¬PatchIn P T t ∧ g ≤ n.sqrt+1 ∧
          ∃ d J : ℕ, 0 < d ∧ P.card*g ≤ n*d ∧ d*T+2^J*t*J < J*(r*(r*B)) ∧ 2^J*t ≤ n.sqrt+1)) :
    Pay P f L K := by
  have hc : 0 < coeff f := by
    have : 0 < setup := by decide
    unfold coeff
    positivity
  obtain ⟨S,hs,hreg,hsize⟩ := pack P (r*(r*(r*(coeff f*B)))) (r*(r*B)) (r*coeff f) T t
    hn (by positivity) (by positivity) (le_of_eq (by ring)) hd hbase hT h
  let w := 2*P.card/L + 1
  have hw' : 2*P.card ≤ w*L :=
    (Nat.lt_mul_div_succ _ hl).le.trans_eq (mul_comm _ _)
  have hu := threeRounds P roles S f startDensity r (coeff f) B L w (by decide) hr hB
    le_rfl hm hl hw hw' (fun _ hy => role_mem (hs hy)) (fun _ hy => (unpack (hs hy)).2.1)
    (triple hs) (initial hs (show 0 < r*(r*B) by positivity) hreg _) hsize
  apply class_pay (hl.trans_le hl') hu
  have hz : w*L ≤ 3*P.card := by
    unfold w
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (2*P.card) L
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ hk)
  unfold factor setup
  rw [mul_assoc 3]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hz)).trans_eq (by ring)
end FixedStretch.Transfer
