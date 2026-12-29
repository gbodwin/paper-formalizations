import Spanning.GeneralLaw

namespace Spanning.Scan
open Finset Color Multi
variable {n : ℕ} {G H : Graph (Vertex n)} {hn : 2 ≤ n} {m : Mode}

def coefficient (n : ℕ) :=
  let L := Nat.clog 2 n
  let j := 100*L
  4+(L+1)*(1+30*j+600*j^2)

theorem optimize {b δ L j : ℕ} (bp : 0 < b) (lo : b ≤ δ)
    (root : n ≤ b^degreePower m) :
    totalBudget m n δ b j (L+1) ≤
      b*power m δ*((4+(L+1)*(1+30*j+600*j^2))*n*b) := by
  let w := b*power m δ*n*b
  have pn : n ≤ power m δ*b := by
    apply root.trans
    cases m with
    | three => exact (pow_two b).le.trans (Nat.mul_le_mul_right _ lo)
    | five => exact (pow_succ b 2).le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 2))
  have a : n^2*b ≤ w := by
    have := Nat.mul_le_mul_left (n*b) pn
    unfold w
    linarith
  have c : n^2*δ ≤ w := by
    cases m with
    | three =>
      change n ≤ b^2 at root
      have := Nat.mul_le_mul_left (n*δ) root
      dsimp [w,power]
      linarith
    | five =>
      change n ≤ b^3 at root
      have h : n ≤ b^2*δ := root.trans ((pow_succ b 2).le.trans (Nat.mul_le_mul_left _ lo))
      have := Nat.mul_le_mul_left (n*δ) h
      dsimp [w,power]
      linarith
  have d : b*power m δ*n ≤ w := Nat.le_mul_of_pos_right _ bp
  have step : budget m n δ b j ≤ (1+30*j+600*j^2)*w := by
    cases m with
    | three =>
      change b*δ*n ≤ w at d
      have x := Nat.mul_le_mul_left j a
      have y := Nat.mul_le_mul_left j c
      have u : 0 ≤ j^2*w := Nat.zero_le _
      simp only [budget]
      linarith
    | five =>
      change b*δ^2*n ≤ w at d
      have x := Nat.mul_le_mul_left (j^2) a
      have y := Nat.mul_le_mul_left (j^2) c
      have u : 0 ≤ j*w := Nat.zero_le _
      simp only [budget]
      linarith
  have start : 4*b*n^2 ≤ 4*w := by linarith
  apply le_trans (Nat.add_le_add start (Nat.mul_le_mul_left (L+1) step))
  unfold w
  exact le_of_eq (by ring)

theorem optimal_size (h : property G hn m (base m n) H) :
    Spanner G H m.stretch ∧ H.card ≤ coefficient n * n * base m n := by
  let b := base m n
  have dp := (delta_range G hn m).1
  have bp := (base_spec m hn).1
  have f : 0 < power m (delta G hn b) := by
    cases m with
    | three => exact dp
    | five => exact pow_pos dp _
  refine ⟨h.1,Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos bp f)⟩
  exact h.2.trans (optimize bp (le_max_left ..) (base_spec m hn).2.2)

open Classical in
theorem general_corollaries (s : Simple G) (hn : 2 ≤ n) (m : Mode) :
    let b := base m n
    let E := tapes G m b
    E.Nonempty ∧ n^95*(E.filter fun z =>
      let H := answerAt G hn m b z.1 z.2
      ¬(Spanner G H m.stretch ∧ H.card ≤ coefficient n * n * b)).card ≤ E.card := by
  classical
  intro b E
  have t := random_orders s hn m b
  refine ⟨t.1,le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) t.2⟩
  intro z hz
  obtain ⟨leg,no⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨leg,fun h => no (optimal_size h)⟩

end Spanning.Scan
