import GateContest
namespace GraphRegularity.Gate
open Machine
variable {R : Type} (score : R → ℚ) (ok : R → Bool) (seed : R) (w : ℕ)

def select (x y : R) : R := if keep (ok x) (ok y) (decide (score x ≤ score y)) then y else x
def winner : List R → R
  | [] => seed
  | x::xs => select score ok x (winner xs)

theorem atPrefix {m p : List R} {x : R} {t : List R} (h : m = p ++ x::t) :
    ∃ hi : p.length < m.length, m[p.length] = x := by
  subst m
  exact ⟨by simp,by rw [List.getElem_append_right le_rfl]; simp⟩

theorem contestRow (m : List R) (h : ∀ x, Fits w (rep (score x)))
    (i j : ℕ) (hi : i < m.length) (hj : j < m.length) (x y : R)
    (hx : m[i] = x) (hy : m[j] = y) (u : Tape) :
    let d := table w (m.map score)
    ∃ z, ∃ hz : z < m.length, m[z] = select score ok x y ∧
      ∃ k ≤ perRow w m.length, Trace tick k (.next d (ok x::u) (i+1) j (ok y))
        (.next d u i z (ok (select score ok x y))) := by
  have t := contest w (m.map score) i j (by simpa) (by simpa)
    (by rw [List.getElem_map]; apply h) (by rw [List.getElem_map]; apply h) u (ok x) (ok y)
  simp only [List.length_map,List.getElem_map,hx,hy] at t
  intro d
  unfold select
  split
  · rename_i e
    rw [ite_eq_left e,ite_eq_left e] at t
    exact ⟨j,hj,hy,t⟩
  · rename_i e
    rw [ite_eq_right e,ite_eq_right e] at t
    exact ⟨i,hi,hx,t⟩

theorem sweep (m : List R) (h : ∀ x, Fits w (rep (score x)))
    (p l : List R) (hm : m = p ++ (l ++ [seed])) :
    let d := table w (m.map score)
    let flags := ((p ++ l).map ok).reverse
    let result := winner score ok seed l
    ∃ j, ∃ hj : j < m.length, m[j] = result ∧
      ∃ k ≤ l.length * perRow w m.length,
        Trace tick k (.next d flags (p ++ l).length (p ++ l).length (ok seed))
          (.next d (p.map ok).reverse p.length j (ok result)) := by
  induction l generalizing p with
  | nil =>
    obtain ⟨hi,eq⟩ := atPrefix hm
    simp only [winner,List.append_nil]
    exact ⟨_,hi,eq,0,Nat.zero_le _,.refl _⟩
  | cons x l ih =>
    have e : (p ++ [x]) ++ l = p ++ x::l := by simp
    obtain ⟨j,hj,hv,k,hk,t⟩ := ih (p ++ [x]) (by simpa using hm)
    obtain ⟨hi,eq⟩ := atPrefix (m := m) (p := p) (x := x) (t := l ++ [seed]) hm
    obtain ⟨z,hz,hz',a,ha,f⟩ := contestRow score ok w m h p.length j hi hj x
      (winner score ok seed l) eq hv (p.map ok).reverse
    rw [e] at t
    have g : ((p ++ [x]).map ok).reverse = ok x::(p.map ok).reverse := by simp
    rw [g,show (p ++ [x]).length = p.length + 1 by simp] at t
    refine ⟨z,hz,hz',k+a,?_,t.trans f⟩
    rw [List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add hk ha
end GraphRegularity.Gate
