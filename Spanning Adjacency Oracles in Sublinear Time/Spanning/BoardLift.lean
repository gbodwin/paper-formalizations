import Spanning.BoardRead

namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h q : ℕ} {V A : Type} [Fintype V] (D : Blocks n b V s h)
    (X : Board b V s) (j : Fin b)

open Classical in
noncomputable def decode (a : Probe n) (z : Cells.Slot s → PortPair V s) : ℕ :=
  if u : ∃ w : World V s, w.M.row (D.row a).2 = z then
    (D.input (Function.update X j u.choose)).reply a
  else 0

theorem decoded (a : Probe n) (w : World V s) :
    D.decode X j a (w.M.row (D.row a).2) = (D.input (Function.update X j w)).reply a := by
  unfold decode
  split
  · rename_i m
    apply D.local_read
    by_cases e : (D.row a).1 = j
    · rw [e,Function.update_self,Function.update_self]
      exact m.choose_spec
    rw [Function.update_of_ne e,Function.update_of_ne e]
  · rename_i m
    exact (m ⟨w,rfl⟩).elim

noncomputable def liftTree : {q : ℕ} → Tree n A q → Cells V s A
| _, .done y => .done y
| _, .call a f =>
  let v := (D.row a).2
  Cells.scan v (fun z => liftTree (f (D.decode X j a z))) univ.toList (fun i => (v,i))

theorem lift_exact (w : World V s) (T : Tree n A q) :
    (D.liftTree X j T).run w.M =
      let r := T.run (D.input (Function.update X j w))
      (r.1,r.2*(s*s)) := by
  induction T with
  | done => simp [liftTree,Cells.run,Tree.run]
  | call a f ih =>
    let v := (D.row a).2
    have t : ∀ i, i ∉ (univ : Finset (Cells.Slot s)).toList →
        (v,i) = w.M.row v i := by simp
    rw [liftTree,Cells.scanned w.M v _ _ _ t]
    simp only [v,D.decoded,ih,Tree.run,length_toList,card_univ,Cells.Slot,Fintype.card_prod,
      Fintype.card_fin,Nat.add_mul,one_mul]

end Spanning.Lower.Exposure.Blocks

namespace Spanning.Lower.Exposure.Blocks
open Finset
variable {n b s h q : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (D : Blocks n b V s h) (X : Board b V s) (j : Fin b)

noncomputable def score (T : Tree n Bool q) (w : World V s) :=
  (T.run (D.input (Function.update X j w))).1

theorem board_gap (T : Tree n Bool q) (a r : PortPair V s)
    (size : (24*(q*(s*s))+1)*(2*(q*(s*s))+3)+(2*(q*(s*s))+3) ≤ h) :
    let S := law a r h true
    let U := law a r h false
    12*yes S (D.score X j T)*U.card ≤
      12*yes U (D.score X j T)*S.card + S.card*U.card := by
  let c := q*(s*s)
  let d := 24*c+1
  let Q := D.liftTree X j T
  have e : decision World.M Q = D.score X j T := by
    funext x
    unfold decision score Q
    rw [D.lift_exact]
  have g := matching_gap (a := a) (b := r) (d := d) (q := c) Q size (by
    intro i w _
    unfold Q
    rw [D.lift_exact]
    exact Nat.mul_le_mul_right _ (T.cost _))
  dsimp only at g ⊢
  rw [e] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d;omega)
  unfold d at *
  linarith [Nat.zero_le ((law a r h true).card*(law a r h false).card)]

end Spanning.Lower.Exposure.Blocks
