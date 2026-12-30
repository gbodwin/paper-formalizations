import Appendix
set_option autoImplicit false
namespace Bridge.Clean
variable {P V W : Type} {E : Edge P V} {A : P → P → Prop} {k : Nat}

/-- Loop-erasure on a walk whose *labels* are already distinct. -/
theorem noRainbow (o : Orders E) (free : Free E A k) {m : Nat} {r : P}
    {v : Nat → V} {e : Nat → P} (bound : m+1 ≤ k) (w : Walk E A r m v e)
    (uniq : ∀ i j, i < j → j < m → e i ≠ e j) : False := by
  induction m using Nat.strongRecOn generalizing v e with
  | ind m ih =>
    by_cases repeats : ∃ i j, i < j ∧ j ≤ m ∧ v i = v j
    · obtain ⟨i,j,lt,le,eq⟩ := repeats
      let u := fun t => if t ≤ i then v t else v (t + (j-i))
      let idx := fun t => if t < i then t else t + (j-i)
      have first : u 0 = v 0 := by simp [u]
      have endpt : u (m - (j-i)) = v m := by
        unfold u
        split
        · rw [show m - (j-i) = i by omega,eq,show j = m by omega]
        · rw [show m - (j-i) + (j-i) = m by omega]
      have river : E r (u 0) (u (m - (j-i))) := by rw [first,endpt]; exact w.river
      have pos : 0 < m - (j-i) := by
        by_cases zero : m - (j-i) = 0
        · rw [zero] at river
          exact False.elim (o.irr river)
        · omega
      have ok : ∀ t, t < m - (j-i) → idx t < m := by
        intro t ht; unfold idx; split <;> omega
      refine ih (m-(j-i)) (by omega) (v := u) (e := fun t => e (idx t)) (by omega)
        ⟨pos,river,?_,fun t h => w.prior _ (ok t h),fun t h => w.diff _ (ok t h)⟩ ?_
      · intro t ht
        have a : u t = v (idx t) := by
          unfold u idx
          split <;> split <;> first | rfl | omega |
            rw [show t = i by omega,show i+(j-i) = j by omega,eq]
        have b : u (t+1) = v (idx t + 1) := by
          unfold u idx
          split <;> split <;> first | rfl | omega | congr 1 <;> omega
        rw [a,b]
        exact w.step _ (ok t ht)
      · intro a b ab hb
        exact uniq _ _ (by unfold idx; split <;> split <;> omega) (ok b hb)
    · exact free bound ⟨w,fun a b h l eq => repeats ⟨a,b,h,l,eq⟩,uniq⟩

theorem nodesOnly (o : Orders E) (free : Free E A k) {F : Edge P W} (g : W → V)
    (project : ∀ p x y, F p x y → E p (g x) (g y)) : Free F A k := by
  intro r m v e bound w
  exact noRainbow o free (v := fun i => g (v i)) (e := e) (r := r) bound
    ⟨w.pos,project _ _ _ w.river,fun i hi => project _ _ _ (w.step i hi),w.prior,w.diff⟩ w.paths
end Bridge.Clean
