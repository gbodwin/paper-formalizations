import GateWalk
namespace GraphRegularity.Gate
open Machine
def perRow (w r : ℕ) := bound w r + 4*r + 6

theorem contest (w : ℕ) (l : List ℚ) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length)
    (hx : Fits w (rep l[i])) (hy : Fits w (rep l[j]))
    (u : Tape) (x y : Bool) :
    let win := keep x y (decide (l[i] ≤ l[j]))
    ∃ k ≤ perRow w l.length,
      Trace tick k (.next (table w l) (x::u) (i+1) j y)
        (.next (table w l) u i (if win then j else i) (if win then y else x)) := by
  intro win
  let d := table w l
  have a := leftT d u 0 j i 0 x y
  have b := rightT d u i 0 j i 0 x y
  simp only [zero_add] at a b
  have c := (compareTable w l i j hi hj hx hy).lift (g := tick) (.run u i j x y)
    (by intro s t h; simp only [tick,h])
  have h := within w hi hj
  have t : Trace tick ((i+1+(j+1)+elapsed w i j)+1)
      (.next d (x::u) (i+1) j y)
      (.run u i j x y (.done d (decide (l[i] ≤ l[j])))) :=
    .cons rfl ((a.trans b).trans c)
  unfold perRow
  cases e : win with
  | true =>
    have z : tick (.run u i j x y (.done d (decide (l[i] ≤ l[j])))) =
        some (.next d u i j y) := by
      unfold win at e
      simp [tick,step,e]
    exact ⟨_,by omega,t.trans (.cons z (.refl _))⟩
  | false =>
    have z : tick (.run u i j x y (.done d (decide (l[i] ≤ l[j])))) =
        some (.dropOld d u i j x) := by
      unfold win at e
      simp [tick,step,e]
    have r := replaceT d u 0 0 i x
    simp only [zero_add] at r
    exact ⟨_,by omega,t.trans (.cons z ((dropT d u i j x).trans r))⟩

end GraphRegularity.Gate
