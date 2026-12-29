import Better.Strip
namespace Better.Balls.Strip
open Finset
variable {l w r : ℕ} {p : Bool}

theorem size (l w : ℕ) : Fintype.card (Node l w) = (l+1)*w := by
  simp [Node]

theorem ball_upper (p : Bool) (x : Node l w) (r : ℕ) :
    (ball (net p l w) x r).card ≤ (2*r+1)*w := by
  let f := fun u : Node l w => (u.1.val+r-x.1.val,u.2)
  have h := (show (ball (net p l w) x r).card ≤
      ((range (2*r+1)) ×ˢ (univ : Finset (Fin w))).card from by
    apply card_le_card_of_injOn f
    · intro u hu
      obtain ⟨a,b,_⟩ := movement (in_ball.mp hu)
      exact mem_product.mpr ⟨mem_range.mpr (by simp only [f]; omega),mem_univ _⟩
    intro u hu v hv eq
    have a := (movement (in_ball.mp hu)).1
    have b := (movement (in_ball.mp hv)).1
    have e := congrArg Prod.fst eq
    simp only [f] at e
    exact Prod.ext (Fin.ext (by omega)) (by have e2 := congrArg Prod.snd eq; exact e2))
  simpa using h

theorem ball_lower (p : Bool) (x : Node l w) (hr : 0 < r) (room : 2*r ≤ l) :
    r*w ≤ (ball (net p l w) x r).card := by
  let base := min x.1.val (l+1-r)
  let f := fun u : Fin r × Fin w => ((⟨base+u.1.val,by unfold base; omega⟩ : Fin (l+1)),u.2)
  have h : (univ : Finset (Fin r × Fin w)).card ≤ (ball (net p l w) x r).card := by
    apply card_le_card_of_injOn f
    · intro u _
      apply in_ball.mpr
      by_cases a : base = x.1.val
      · exact nearby hr (by simp only [f]; omega) (by simp only [f]; omega)
          (.inr (.inr (by simp only [f]; omega)))
      have b : base = l+1-r := by unfold base at *; omega
      exact nearby hr (by simp only [f]; omega) (by simp only [f]; omega)
        (.inr (.inr (by simp only [f]; omega)))
    intro u _ v _ eq
    have e := congrArg (fun z => z.1.val) eq
    simp only [f] at e
    exact Prod.ext (Fin.ext (by omega)) (by have e2 := congrArg Prod.snd eq; exact e2)
  simpa using h

end Better.Balls.Strip
