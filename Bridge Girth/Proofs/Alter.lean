import Draw
set_option autoImplicit false
namespace Bridge.Clean
variable {X : Type} {s t : List X} {pool : List (X → Prop)} {c : Nat}
theorem puncture (nd : t.Nodup) (x : X) :
    ∃ u : List X, u.Sublist t ∧ x ∉ u ∧ t.length ≤ u.length+1 := by
  let u := select t (fun y => ¬ y=x)
  have le : count t (fun y => y=x) ≤ [x].length := by
    apply (sub.nodup nd).length_le_of_subset
    intro y hy
    exact List.mem_singleton.mpr (sel.mp hy).2
  have total : count t (fun y => y=x) + u.length = t.length := part _ _
  exact ⟨u,sub,fun h => (sel.mp h).2 rfl,by simp at le; omega⟩

theorem alter (nd : t.Nodup) (real : ∀ R ∈ pool, ∃ x ∈ s, R x) :
    ∃ u : List X, u.Sublist t ∧ (∀ R ∈ pool, ¬ survives s R u) ∧
      t.length ≤ u.length + waste s t pool := by
  induction pool with
  | nil => exact ⟨t,List.Sublist.refl _,by simp,by omega⟩
  | cons R pool ih =>
    obtain ⟨v,vt,clear,bound⟩ := ih (fun r h => real r (List.mem_cons_of_mem _ h))
    by_cases yes : survives s R t
    · obtain ⟨x,hx,hit⟩ := real R (by simp)
      obtain ⟨u,uv,absent,le⟩ := puncture (vt.nodup nd) x
      refine ⟨u,uv.trans vt,?_,?_⟩
      · intro r hr h
        rcases List.mem_cons.mp hr with eq|mem
        · subst r; exact absent (h _ hx hit)
        exact clear r mem (fun _ a b => uv.subset (h _ a b))
      simp only [waste,count,select,List.filter_cons,yes,decide_true,ite_true,List.length_cons] at bound ⊢
      omega
    refine ⟨v,vt,?_,?_⟩
    · intro r hr h
      rcases List.mem_cons.mp hr with eq|mem
      · subst r; exact yes (fun _ a b => vt.subset (h _ a b))
      exact clear _ mem h
    simpa [waste,count,select,yes] using bound

def Cover (s : List X) (good : List X → Prop) (pool : List (X → Prop)) :=
  (∀ R ∈ pool, ∃ x ∈ s, R x) ∧
    ∀ t : List X, t.Sublist s → (∀ R ∈ pool, ¬ survives s R t) → good t

/-- Probabilistic alteration using only exact integer arithmetic. -/
theorem alteration (nd : s.Nodup) {good : List X → Prop} (cover : Cover s good pool)
    (cheap : 2*(c+1)*risk s c pool ≤ (c+1)^s.length*s.length) :
    ∃ u : List X, u.Sublist s ∧ good u ∧ s.length ≤ 2*(c+1)*u.length := by
  by_cases small : s = []
  · subst s
    exact ⟨[],List.Sublist.refl _,cover.2 _ (List.Sublist.refl _) (by
      intro R hr; obtain ⟨_,a,_⟩ := cover.1 R hr; simp at a),Nat.zero_le _⟩
  have nz := List.length_pos_iff.mpr small
  apply Classical.byContradiction
  intro fail
  let b := c+1
  let U := (s.length-1)/(2*b)
  have upper : ∀ t : List X, t.Sublist s → t.length ≤ U + waste s t pool := by
    intro t st
    obtain ⟨u,ut,clear,le⟩ := alter (st.nodup nd) cover.1
    have us := ut.trans st
    have lt : 2*b*u.length < s.length := Nat.lt_of_not_ge
      (fun e => fail ⟨u,us,cover.2 u us clear,e⟩)
    have limit : u.length ≤ U := (Nat.le_div_iff_mul_le
      (show 0 < 2*b by unfold b; omega)).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have av := drawMono c (f := List.length) (g := fun t => U + waste s t pool) upper
  rw [drawAdd,drawConst,drawWaste nd] at av
  have price := Nat.mul_le_mul_left (2*b) av
  rw [Nat.mul_add (2*b),Nat.mul_left_comm (2*b) ((c+1)^s.length),Nat.mul_assoc 2 b (draw c s List.length)] at price
  have tight : 2*b*U < s.length := Nat.lt_of_le_of_lt (Nat.mul_div_le (s.length-1) _) (by omega)
  have low := Nat.mul_lt_mul_of_pos_left tight (show 0 < b^s.length from Nat.pow_pos (by unfold b; omega))
  unfold b at low price
  rw [drawSize] at price
  omega

theorem riskBound {m : Nat} (large : ∀ R ∈ pool, m ≤ count s R) (c : Nat) :
    (c+1)^m * risk s c pool ≤ (c+1)^s.length * pool.length := by
  induction pool with
  | nil => simp [risk]
  | cons R pool ih =>
    have bound := ih (fun r h => large r (List.mem_cons_of_mem _ h))
    have le := large R (by simp)
    have sum := part s R
    have step := Nat.pow_le_pow_right (show 0 < c+1 by omega)
      (show m+count s (fun x => ¬ R x) ≤ s.length by omega)
    rw [Nat.pow_add] at step
    simp only [risk,List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.mul_succ] at bound ⊢
    omega

theorem fewMasks {good : List X → Prop} (nd : s.Nodup) (cover : Cover s good pool)
    {m : Nat} (large : ∀ R ∈ pool, m ≤ count s R)
    (few : 2*(c+1)*pool.length ≤ (c+1)^m * s.length) :
    ∃ u : List X, u.Sublist s ∧ good u ∧ s.length ≤ 2*(c+1)*u.length := by
  apply alteration nd cover
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (c+1)^m from Nat.pow_pos (by omega))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (riskBound large c))
  rw [Nat.mul_left_comm,Nat.mul_left_comm ((c+1)^m)]
  exact Nat.mul_le_mul_left _ few

end Bridge.Clean
