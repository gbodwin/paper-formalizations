import ReachabilityPreservers.Transport
namespace ReachabilityPreservers.Rounding
open Finset Density
variable {V : Type*} [LinearOrder V] [Fintype V] {G H Q : Graph V} {d : ℕ}

structure Walk (H : Graph V) (s t : V) (d : ℕ) (w : ℕ → V) : Prop where
  first : w 0 = s
  last : w d = t
  moves : ∀ i < d, w i = w (i+1) ∨ (w i,w (i+1)) ∈ H
  newHead : ∀ i < d, w i ≠ w (i+1) → w (i+1) ∉ layer H s i

omit [Fintype V] in
theorem walk {s t : V} (m : t ∈ layer H s d) : ∃ w, Walk H s t d w := by
  induction d generalizing t with
  | zero =>
    rw [layer] at m
    exact ⟨fun _ => s,rfl,(mem_singleton.mp m).symm,by simp,by simp⟩
  | succ i ih =>
    have ex : ∃ u ∈ layer H s i, (u = t ∨ (u,t) ∈ H) ∧ (u ≠ t → t ∉ layer H s i) := by
      by_cases a : t ∈ layer H s i
      · exact ⟨t,a,.inl rfl,by simp⟩
      obtain ⟨⟨u,v⟩,b,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left a)
      exact ⟨u,(mem_filter.mp b).2,.inr (mem_filter.mp b).1,fun _ => a⟩
    obtain ⟨u,b,r,l⟩ := ex
    obtain ⟨w,h⟩ := ih b
    refine ⟨fun j => if j ≤ i then w j else t,by simp [h.first],by simp,?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|lt
      · simpa [eq,h.last] using r
      simpa [lt.le,show j+1 ≤ i from lt] using h.moves j lt
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|lt
      · simpa [eq,h.last] using l
      simpa [lt.le,show j+1 ≤ i from lt] using h.newHead j lt

omit [Fintype V] in
theorem Walk.cost {s t : V} {w : ℕ → V} (h : Walk H s t d w)
    (e : V × V) (ne : e.1 ≠ e.2) :
    (∑ i ∈ range d, point (w i,w (i+1)) 1 e) ≤ if e ∈ H then 1 else 0 := by
  have a (j : ℕ) (l : j ≤ d) : w j ∈ layer H s j := by
    induction j with
    | zero => simp [layer,h.first]
    | succ j ih => exact advance (ih (by omega)) (h.moves j l)
  let S := (range d).filter fun i => e = (w i,w (i+1))
  have z (i : ℕ) (m : i ∈ S) : i < d ∧ e = (w i,w (i+1)) :=
    ⟨mem_range.mp (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have b (i j : ℕ) (u : i ∈ S) (v : j ∈ S) : j ≤ i := by
    by_contra! l
    obtain ⟨m,r⟩ := z i u
    obtain ⟨n,y⟩ := z j v
    have eq := congrArg Prod.snd (r.symm.trans y)
    apply h.newHead j n (by simpa [y] using ne)
    rw [← show w (i+1) = w (j+1) from eq]
    exact later l (a _ m)
  change (∑ i ∈ range d, if e = (w i,w (i+1)) then 1 else 0) ≤ _
  rw [← card_filter]
  by_cases y : e ∈ H
  · rw [ite_eq_left y]
    exact card_le_one.mpr fun u hu v hv => le_antisymm (b v u hv hu) (b u v hu hv)
  have empty : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i m
    obtain ⟨l,r⟩ := z i m
    exact y (r.symm ▸ (h.moves i l).resolve_left (by simpa [r] using ne))
  exact (show S.card ≤ _ from by simp [empty])

theorem integral (sub : H ⊆ G) (h : Q.card ≤ 2*(closePairs H Q d).card) :
    ∃ y : LP V, y.Feasible G Q d ∧ y.scale = 1 ∧ y.cost G = H.card := by
  classical
  let T := closePairs H Q d
  let w : V × V → ℕ → V := fun p => if m : p ∈ T then
    (walk (mem_filter.mp m).2).choose else fun _ => p.1
  let z := fun p => if p ∈ T then 1 else 0
  let x : LP V := ⟨1,fun e => if e ∈ H then 1 else 0,z,
    fun p i => point (w p i) (z p),fun p i => point (w p i,w p (i+1)) (z p)⟩
  have good (p) (m : p ∈ T) : Walk H p.1 p.2 d (w p) := by
    simp only [w,m,↓reduceDIte]
    exact (walk (mem_filter.mp m).2).choose_spec
  refine ⟨x,⟨Nat.one_pos,?_,?_⟩,rfl,?_⟩
  · change Q.card*1 ≤ 2*(∑ p ∈ Q, if p ∈ T then 1 else 0)
    have eq : Q.filter (fun p => p ∈ T) = T := by
      ext p; simp; exact fun m => (mem_filter.mp m).1
    rw [mul_one,← card_filter,eq]
    exact h
  · intro p _
    refine ⟨by simp [x,z]; split <;> decide,?_,?_,?_,?_⟩
    · by_cases m : p ∈ T
      · simp [x,(good p m).first]
      funext; simp [x,z,m,point]
    · by_cases m : p ∈ T
      · simp [x,(good p m).last]
      funext; simp [x,z,m,point]
    · intro i hi
      constructor
      · intro u
        by_cases e : u = w p i <;> simp [x,point,e]
      · intro v
        by_cases e : v = w p (i+1) <;> simp [x,point,e]
      intro u v l
      simp only [x,point,z,Prod.mk.injEq] at l
      split at l
      next e =>
        split at l
        next m =>
          rw [e.1,e.2]
          exact ((good p m).moves i hi).imp_right (fun y => sub y)
        omega
      omega
    · intro e _ ne
      by_cases m : p ∈ T
      · simpa only [x,z,m,↓reduceIte] using (good p m).cost e ne
      simp [x,z,m,point]
  · change (∑ e ∈ G, if e ∈ H then 1 else 0) = H.card
    rw [← card_filter,show G.filter (fun e => e ∈ H) = H from by ext e; simp; exact fun m => sub m]
end ReachabilityPreservers.Rounding
