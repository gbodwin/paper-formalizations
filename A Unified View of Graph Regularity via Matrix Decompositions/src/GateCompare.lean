import GateSigned
namespace GraphRegularity.Gate
open Machine

def elapsed (w i j : ℕ) := 2*(i+j+2)*(w+1) + 8*w^2 + 19*w + 13
def bound (w r : ℕ) := 4*r*(w+1) + 8*w^2 + 19*w + 13

theorem compareTable (w : ℕ) (l : List ℚ) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length)
    (hx : Fits w (rep l[i])) (hy : Fits w (rep l[j])) :
    Trace step (elapsed w i j) (start (table w l) i j)
      (.done (table w l) (decide (l[i] ≤ l[j]))) := by
  let d := table w l
  let x := word w l[i]
  let y := word w l[j]
  have a := (indexed w l i hi).lift (g := step) (.first j) (by
    intro u v h; simp only [step,h])
  have b := (indexed w l j hj).lift (g := step) (.second x) (by
    intro u v h; simp only [step,h])
  obtain ⟨p,hp,vp,t⟩ := crossProduct hx hy
  obtain ⟨q,hq,vq,u⟩ := crossProduct hy hx
  have c := t.lift (g := step) (.left d x.neg y.neg y.num x.den) (by
    intro u v h; simp only [step,h])
  have e := u.lift (g := step) (.right d x.neg y.neg p) (by
    intro u v h; simp only [step,h])
  have f := cmpSigned d x.neg y.neg p q (hp.trans hq.symm)
  rw [hp,vp,vq] at f
  rw [← crosses,show elapsed w i j =
      readCost w i + (readCost w j + (mulBudget w + (mulBudget w + (3*w+1+1)+1)+1)+1) by
        unfold elapsed readCost mulBudget; ring]
  exact a.trans (.cons rfl (b.trans (.cons rfl (c.trans (.cons rfl (e.trans (.cons rfl f)))))))

theorem within {r i j : ℕ} (w : ℕ) (hi : i < r) (hj : j < r) :
    elapsed w i j ≤ bound w r := by
  unfold elapsed bound
  have h : 2*(i+j+2) ≤ 4*r := by omega
  gcongr

theorem runTable (w : ℕ) (l : List ℚ) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length)
    (hx : Fits w (rep l[i])) (hy : Fits w (rep l[j])) :
    (Trace.advance step)^[bound w l.length] (start (table w l) i j) =
      .done (table w l) (decide (l[i] ≤ l[j])) := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (within w hi hj)
  rw [h,add_comm,Function.iterate_add_apply,(compareTable w l i j hi hj hx hy).run]
  exact Function.iterate_fixed (by rfl) k

end GraphRegularity.Gate
