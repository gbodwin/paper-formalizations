import ReachabilityPreservers.JunctionRate

namespace ReachabilityPreservers.MDGC
open Finset Density
variable {V : Type*} [LinearOrder V] [Fintype V] {G : Graph V} {d : Bool} {s : V}
  {T : V → Prop} {h B D : ℕ}

/-- Graft a final layer onto a metric tree. Each new target chooses just
one copy of its parent, even if multiple paths reached that label. -/
theorem graft (a : Short G d h s T B) (W : Finset V) (b : D ≤ Fintype.card V)
    (e : ∀ w ∈ W, ∃ v, T v ∧ (if d then w ∈ layer G v D else v ∈ layer G w D)) :
    Short G d (h+1) s (fun w => w ∈ W) (B+W.card*D) := by
  induction h generalizing s T B W with
  | zero =>
    refine ⟨fun v w => v ∈ W ∧ w = v,fun v => if v ∈ W then D else 0,?_,
      fun w m => ⟨w,m,rfl⟩,?_⟩
    · rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact Nat.le_add_left _ _
    rintro v ⟨w,m,_⟩
    obtain ⟨u,t,l⟩ := e v m
    rw [show u = s from a u t] at l
    exact ⟨D,0,b,by simp [m],l,fun _ y => y.2⟩
  | succ i ih =>
    obtain ⟨U,c,cost,cover,step⟩ := a
    have pick (w : V) : ∃ v, w ∈ W → ∃ u, U v u ∧
        (if d then w ∈ layer G u D else u ∈ layer G w D) := by
      by_cases m : w ∈ W
      · obtain ⟨u,t,l⟩ := e w m
        obtain ⟨v,r⟩ := cover u t
        exact ⟨v,fun _ => ⟨u,r,l⟩⟩
      exact ⟨w,fun p => (m p).elim⟩
    choose f pf using pick
    let Y := fun v => W.filter fun w => f w = v
    refine ⟨fun v w => w ∈ Y v,fun v => c v + (Y v).card*D,?_,
      fun w m => ⟨f w,mem_filter.mpr ⟨m,rfl⟩⟩,?_⟩
    · rw [sum_add_distrib,← sum_mul,← card_eq_sum_card_fiberwise
        (s := W) (t := univ) (f := f) (fun _ _ => mem_univ _)]
      exact Nat.add_le_add_right cost _
    intro v z
    have p : ∀ w ∈ Y v, ∃ u, U v u ∧
        (if d then w ∈ layer G u D else u ∈ layer G w D) := by
      intro w m
      obtain ⟨l,r⟩ := mem_filter.mp m
      rw [← r]
      exact pf w l
    obtain ⟨w,m⟩ := z
    obtain ⟨u,x,_⟩ := p w m
    obtain ⟨l,k,n,y,r,t⟩ := step v ⟨u,x⟩
    exact ⟨l,k+(Y v).card*D,n,by rw [← add_assoc]; exact Nat.add_le_add_right y _,r,ih t (Y v) p⟩
end ReachabilityPreservers.MDGC
