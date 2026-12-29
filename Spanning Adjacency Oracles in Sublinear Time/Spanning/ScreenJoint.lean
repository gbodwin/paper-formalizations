import Spanning.ScreenGate

namespace Spanning.Stage
open Multi Scan GeneralRead
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {D s b r : K}

def Screened (I : Input n) (hn : 2 ≤ n) (δ u r T : K) :=
  ∃ i j : ℕ, Fintype.card (Screen.Tape n T) = 2^i ∧ Fintype.card (Second I) = 2^j ∧
    rare (n^91) (fun x : RandomPair I T =>
      (spent I T x i j:K) ≤ budget n u r ∧
      Outcome .five I (budget n u r) (sizeFive n δ r) (choose I hn T x))

theorem screened (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (rp : 0 < r) (ru : r ≤ 1)
    (nr : 1 ≤ (n:K)*r) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    Screened I hn δ (min (D/δ) s) r (max b (1/r)) := by
  intro δ
  let T := max b (1/r)
  let u := min (D/δ) s
  have dp : 0 < δ := (zero_lt_one.trans_le bp).trans_le (le_max_left ..)
  have up : 0 ≤ u := le_min (div_nonneg (root ▸ sq_nonneg s) dp.le) sp
  obtain ⟨t1,tn,t2⟩ := Screen.threshold rp ru nr bp be
  have tp : 0 < T := zero_lt_one.trans_le t1
  have price := Screen.pay hn rp nr tp tn (le_max_right ..)
  obtain ⟨i,ic,ie⟩ := Screen.samples_fair n (Screen.batch n T)
  have ip := (Nat.cast_le (α := K)).mpr ic |>.trans price
  obtain ⟨⟨j,je,jp⟩,q⟩ := at_one I hn sp root avg bp be
  let P (x : Screen.Tape n T) := Screen.Safe D T (Screen.screen (Screen.hits I) x)
  have z : rare (n^91) (fun x : RandomPair I T => P x.1 ∧ AtOne I hn δ u x.2) :=
    by
      classical
      unfold rare
      apply le_trans _ (Screen.two_events hn P _ (Screen.mistakes I hn tp tn avg) q)
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact hx
  refine ⟨i,j,ie,je,z.weaken ?_⟩
  intro x ok
  obtain ⟨a,c⟩ := ok
  have md := Screen.below_average I hn avg
  have y : Screen.Safe D T (Screen.run I x.1) := by rw [Screen.run_eq];exact a
  unfold choose spent
  dsimp only
  split
  · rename_i pos
    have h := y.2 pos
    have dd : δ ≤ 1024*D := max_le ((le_max_left ..).trans h)
      (md.trans (by linarith [root,sq_nonneg s]))
    have lc := Screen.dense_charge t1 dp dd sp root h
    obtain ⟨qtime,H,g,f,e⟩ := c
    exact ⟨Screen.both_cost rp ip jp lc, Screen.both_cost rp price qtime lc,H,g,f,
      e.trans (Screen.monotone_size n _ rp ru dp)⟩
  · rename_i neg
    have h := y.1 (Bool.eq_false_iff.mpr neg)
    have dt : δ ≤ T := max_le (le_max_left ..) (md.trans h)
    have small := Screen.whole_sparse I avg rp dp dt h t2
    have e : (I.graph.card:K) ≤ sizeFive n δ r :=
      small.trans (Screen.input_size _ _ rp dp (by unfold fiveFactor;omega))
    have w := whole I .five (show 0 ≤ (0:K) from le_refl _) e
    exact ⟨Screen.first_cost _ _ up rp ip,Screen.first_cost _ _ up rp price,w.2⟩

end Spanning.Stage
