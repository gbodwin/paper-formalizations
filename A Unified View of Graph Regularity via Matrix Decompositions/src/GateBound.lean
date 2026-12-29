import GateWinner
namespace GraphRegularity.Gate
open Machine

def budget (w n : ℕ) := n+1 + (n * perRow w (n+1) + 1)

theorem polynomial (w n : ℕ) :
    budget w n = 8*n*w^2 + 4*n^2*w + 8*n^2 + 23*n*w + 28*n + 2 := by
  unfold budget perRow bound
  ring

variable {R : Type} (score : R → ℚ) (ok : R → Bool) (seed : R) (w : ℕ)

theorem scanTime (l : List R) (h : ∀ x, Fits w (rep (score x))) :
    let m := l ++ [seed]
    let d := table w (m.map score)
    let result := winner score ok seed l
    ∃ j, ∃ hj : j < m.length, m[j] = result ∧
      (Trace.advance tick)^[budget w l.length] (.load d (l.map ok) [] 0 0 (ok seed)) =
        .out d j (ok result) := by
  intro m d result
  obtain ⟨j,hj,eq,k,hk,t⟩ := sweep score ok seed w m h [] l rfl
  have a := loadT d [] 0 0 (ok seed) (l.map ok)
  simp only [List.length_map,List.append_nil,zero_add] at a
  have r : Trace tick (l.length+1+(k+1)) (.load d (l.map ok) [] 0 0 (ok seed))
      (.out d j (ok result)) := a.trans (t.trans (.cons rfl (.refl _)))
  have e : l.length+1+(k+1) ≤ budget w l.length := by
    rw [show m.length = l.length+1 by simp [m]] at hk
    unfold budget
    omega
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le e
  refine ⟨j,hj,eq,?_⟩
  rw [hq,add_comm _ q,Function.iterate_add_apply,r.run]
  exact Function.iterate_fixed (by rfl) q
end GraphRegularity.Gate
