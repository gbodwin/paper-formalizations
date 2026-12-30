import TwoWay
set_option autoImplicit false
namespace Bridge.Clean.Time
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V}
  {k m : Nat} {r : P} {v : Nat → V} {e : Nat → P}

theorem Law.path (d : Law E A s k) (w : Walk E A r m v e) (lim : m+1 ≤ k)
    (inj : ∀ i j, i < j → j < m → e i ≠ e j) : False := by
  induction m using Nat.strongRecOn generalizing v e with
  | ind m ih =>
    by_cases simple : ∀ i j, i < j → j ≤ m → v i ≠ v j
    · exact d.free lim ⟨w,simple,inj⟩
    have collision : ∃ i j, i < j ∧ j ≤ m ∧ v i = v j := by
      apply Classical.byContradiction
      intro no
      exact simple (fun i j a b h => no ⟨i,j,a,b,h⟩)
    obtain ⟨i,j,lt,le,equal⟩ := collision
    let u := fun t => if t ≤ i then v t else v (t + (j-i))
    let a := fun t => if t < i then e t else e (t + (j-i))
    have first : u 0 = v 0 := by simp [u]
    have endpt : u (m - (j-i)) = v m := by
      unfold u
      split
      · rw [show m - (j-i) = i by omega,← show j=m by omega]
        exact equal
      · rw [show m - (j-i) + (j-i) = m by omega]
    have river : E r (u 0) (u (m - (j-i))) := by rw [first,endpt]; exact w.river
    have pos : 0 < m - (j-i) := by
      by_cases zero : m - (j-i) = 0
      · rw [zero] at river
        exact False.elim (d.sys.irr river)
      omega
    refine ih (m - (j-i)) (by omega) (v := u) (e := a) ⟨pos,river,?_,?_,?_⟩ (by omega) ?_
    · intro t ht
      rcases Nat.lt_trichotomy t i with h|h|h
      · simpa [a,u,h,Nat.le_of_lt h, show t+1 ≤ i by omega] using w.step t (by omega)
      · subst t
        simpa [a,u,equal, show ¬ i+1 ≤ i by omega, show i+(j-i) = j by omega,
          show i+1+(j-i) = j+1 by omega] using w.step j (by omega)
      simpa [a,u, Nat.not_le.mpr h,show ¬ t < i by omega,
        show ¬ t+1 ≤ i by omega, show t+1+(j-i) = t+(j-i)+1 by omega]
        using w.step (t+(j-i)) (by omega)
    · intro t ht; unfold a; split <;> exact w.prior _ (by omega)
    · intro t ht; unfold a; split <;> exact w.diff _ (by omega)
    intro o p op bound
    unfold a
    split <;> split <;> exact inj _ _ (by omega) (by omega)

def Rim (s : Rows P V) (A : P → P → Prop) (r : P) (m : Nat) (v : Nat → V)
    (q : Nat → Key P) :=
  (∀ i, i < m → present s (q i) (v i) ∧ present s (q i) (v (i+1)) ∧
    v i ≠ v (i+1) ∧ ∀ a, has (q i) a → A a r) ∧
  (∀ i j, i < j → j < m → apart (q i) (q j))

variable {q : Nat → Key P}

theorem Law.forward (d : Law E A s k) (rim : Rim s A r m v q)
    (pos : 0 < m) (lim : m+1 ≤ k) (e : E r (v 0) (v m)) : False := by
  have steps : ∀ i, ∃ p, i < m → has (q i) p ∧ E p (v i) (v (i+1)) := by
    intro i
    by_cases h : i < m
    · obtain ⟨a,b,c,_⟩ := rim.1 i h
      obtain ⟨p,f,g⟩ := d.both a b c
      exact ⟨p,fun _ => ⟨f,g⟩⟩
    exact ⟨r,fun a => False.elim (h a)⟩
  let f := fun i => Classical.choose (steps i)
  have ok : ∀ i, i < m → has (q i) (f i) ∧ E (f i) (v i) (v (i+1)) :=
    fun i => Classical.choose_spec (steps i)
  have pri : ∀ i, i < m → A (f i) r :=
    fun i h => (rim.1 i h).2.2.2 _ (ok i h).1
  refine d.path (v := v) (e := f) (m := m) ⟨pos,e,fun i h => (ok i h).2,pri,?_
    ⟩ lim ?_
  · intro i h eq
    exact d.ord.irr r (eq ▸ pri i h)
  intro i j lt h same
  exact rim.2 i j lt h _ (ok i (by omega)).1 (same.symm ▸ (ok j h).1)

theorem Law.noRim (d : Law E A s k) (rim : Rim s A r m v q)
    (pos : 0 < m) (lim : m+1 ≤ k) (first : inc s r (v 0)) (last : inc s r (v m))
    (ne : v 0 ≠ v m) : False := by
  rcases d.sys.total first last ne with e|e
  · exact d.forward rim pos lim e
  let v' := fun i => v (m-i)
  let q' := fun i => q (m-(i+1))
  have rev : Rim s A r m v' q' := by
    constructor
    · intro i h
      obtain ⟨a,b,c,f⟩ := rim.1 (m-(i+1)) (by omega)
      rw [show m-(i+1)+1=m-i by omega] at b c
      exact ⟨b,a,c.symm,f⟩
    intro i j lt le
    exact (rim.2 (m-(j+1)) (m-(i+1)) (by omega) (by omega)).rev
  exact d.forward rev pos lim (by simpa only [v',Nat.sub_zero,Nat.sub_self] using e)
end Bridge.Clean.Time
