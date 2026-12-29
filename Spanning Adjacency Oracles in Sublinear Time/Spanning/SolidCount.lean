import Spanning.SolidMass
import Spanning.BoardCount

namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h p q k u l : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (D : Blocks n b V s h) (X : Board b V s) (j : Fin b)
    (P : Scheme n p q)

def AllSolid (Y : Board b V s) := ∀ z, (Y z).M.Solid

omit [DecidableEq V] in
theorem supported (m : X ∈ boards (Connected.ordinary V s) b) : AllSolid X :=
  fun z => (in_solid.mp (Fintype.mem_piFinset.mp m z)).2

theorem solid_gap (T : Tree n Bool q) (a r : PortPair V s)
    (size : 2*(24*(q*(s*s))+1)*(2*(q*(s*s))+3)+2*(2*(q*(s*s))+3) ≤ h) :
    let S := Connected.law a r h true
    let U := Connected.law a r h false
    12*yes S (D.score X j T)*U.card ≤
      12*yes U (D.score X j T)*S.card + S.card*U.card := by
  let c := q*(s*s)
  let d := 24*c+1
  let Q := D.liftTree X j T
  have e : decision World.M Q = D.score X j T := by
    funext x
    unfold decision score Q
    rw [D.lift_exact]
  have g := Connected.matching_gap (a := a) (b := r) (d := d) (q := c) Q size (by
    intro i w _
    unfold Q
    rw [D.lift_exact]
    exact Nat.mul_le_mul_right _ (T.cost _))
  dsimp only at g ⊢
  rw [e] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d;omega)
  unfold d at *
  linarith [Nat.zero_le ((Connected.law a r h true).card*(Connected.law a r h false).card)]

omit [DecidableEq V] in
theorem solid_force (live : AllSolid X) (a r : PortPair V s) (w : World V s) (m : w ∈ Connected.law a r h true)
    (ok : ∀ Y, AllSolid Y → 2*P.coins.card ≤ 3*(wins P (D.input Y) k false).card) :
    2*P.coins.card ≤ 3*(yes P.coins (fun i => D.score X j (D.reader X j P a r i) w)+
      (D.losses X j P).card) := by
  classical
  let Y := Function.update X j w
  let A := P.coins.filter fun i => D.score X j (D.reader X j P a r i) w = true
  have t : w ∈ Exposure.law a r h true ∧ w.M.Solid := in_solid.mp m
  have ls : AllSolid Y := by
    intro v
    by_cases e : v = j
    · simpa [Y,e] using t.2
    · simpa [Y,e] using live v
  have cut := D.bridge Y j a r (by simpa [Y] using t.1)
  obtain ⟨c,z⟩ := cut
  have sub : wins P (D.input Y) k false ⊆ A ∪ D.losses X j P := by
    intro i mi
    obtain ⟨hi,H,sp,_,ans⟩ := mem_filter.mp mi
    by_cases v : j ∈ D.seen X (P.program i)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,v⟩)
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨hi,?_⟩
    rw [D.missed X j P _ _ i v]
    exact (ans _ _ (by simp)).mpr (bridge_required sp z)
  exact (ok Y ls).trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..)))

theorem solid_per_input (j : Fin b) (X : Board b V s) (liveX : AllSolid X) (a : PortPair V s)
    (sz : Fintype.card V = 2*h) (hp : 5 ≤ h)
    (odd : h = 2*l+1) (sq : s*s = 2*u+1) (up : 0 < u)
    (size : 2*(24*(q*(s*s))+1)*(2*(q*(s*s))+3)+2*(2*(q*(s*s))+3) ≤ h)
    (ok : ∀ Y, AllSolid Y → 2*P.coins.card ≤ 3*(wins P (D.input Y) k false).card) :
    P.coins.card*(Connected.ordinary V s).card ≤
      2*(∑ w ∈ Connected.ordinary V s, D.actual (Function.update X j w) j P a) +
      2*(D.losses X j P).card*(Connected.ordinary V s).card := by
  let A := fun r i => D.score X j (D.reader X j P a r i)
  have g := Connected.port_mass sz hp odd sq up a P.coins A (e := (D.losses X j P).card)
    (fun r _ i _ => D.solid_gap X j _ a r size)
    (fun r _ w m => D.solid_force X j P liveX a r w m ok)
  exact g.trans (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (sum_le_sum fun w _ => D.honest X j P a w)) (le_refl _))

theorem solid_per_port (j : Fin b) (a : PortPair V s)
    (sz : Fintype.card V = 2*h) (hp : 5 ≤ h)
    (odd : h = 2*l+1) (sq : s*s = 2*u+1) (up : 0 < u) (live : (Connected.ordinary V s).Nonempty)
    (size : 2*(24*(q*(s*s))+1)*(2*(q*(s*s))+3)+2*(2*(q*(s*s))+3) ≤ h)
    (ok : ∀ Y, AllSolid Y → 2*P.coins.card ≤ 3*(wins P (D.input Y) k false).card) :
    (boards (Connected.ordinary V s) b).card*P.coins.card ≤
      2*(∑ X ∈ boards (Connected.ordinary V s) b, D.actual X j P a) +
      2*(∑ X ∈ boards (Connected.ordinary V s) b, (D.losses X j P).card) :=
  average_redraw _ live j (fun X => D.actual X j P a) (fun X => (D.losses X j P).card)
    P.coins.card (fun X hx => D.solid_per_input P j X (supported X hx) a sz hp odd sq up size ok)

theorem solid_count (sz : Fintype.card V = 2*h) (hp : 5 ≤ h)
    (odd : h = 2*l+1) (sq : s*s = 2*u+1) (up : 0 < u) (live : (Connected.ordinary V s).Nonempty)
    (size : 2*(24*(q*(s*s))+1)*(2*(q*(s*s))+3)+2*(2*(q*(s*s))+3) ≤ h)
    (ok : ∀ Y, AllSolid Y → 2*P.coins.card ≤ 3*(wins P (D.input Y) k false).card) :
    b*Fintype.card (PortPair V s) ≤ 12*k+6*p*Fintype.card (PortPair V s) := by
  let U := boards (Connected.ordinary V s) b
  let Z := Tests b V s
  let m := Fintype.card (PortPair V s)
  have tests : Fintype.card Z = b*m := by
    change Fintype.card (Fin b × PortPair V s) = _
    rw [Fintype.card_prod,Fintype.card_fin]
  have l := sum_le_sum (s := (univ : Finset Z))
    (fun z _ => D.solid_per_port P z.1 z.2 sz hp odd sq up live size ok)
  have r := sum_le_sum (s := U) (fun X hx => D.upper X P (ok X (supported X hx)))
  have t := sum_le_sum (s := U) (fun X _ => D.total_loss P X)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,tests,sum_add_distrib,← mul_sum,
      ← mul_sum,sum_comm (s := univ) (t := U),sum_comm (s := univ) (t := U)] at l
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at r
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at t
  have e : Fintype.card (Tests b V s) = b*Fintype.card (PortPair V s) := tests
  rw [e] at r
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (card_pos.mpr (boards_live live b))
    (card_pos.mpr P.live))
  unfold m U at *
  linarith only [l,r,t]

end Spanning.Lower.Exposure.Blocks

