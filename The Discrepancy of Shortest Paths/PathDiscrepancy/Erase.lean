import PathDiscrepancy.SplitCost
/-! A projected walk can repeat vertices. Erasure decreases its cost strictly
for positive weights. For the binary split weights we need only nonincrease. -/
namespace PathDiscrepancy.Ordered
variable {V R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {x y s t : V} {p : List V}

theorem suffix_route (nn : ∀ u v, a u v → 0 ≤ w u v) (h : p.IsChain a)
    (endp : p.getLast? = some t) (nd : p.Nodup) (hx : x ∈ p) :
    ∃ q, route a x t q ∧ q.Nodup ∧ cost w q ≤ cost w p := by
  induction p using List.twoStepInduction with
  | nil => simp at hx
  | singleton u =>
    have e : x = u := List.mem_singleton.mp hx
    subst x
    exact ⟨[u],⟨rfl,endp,h⟩,nd,le_rfl⟩
  | cons_cons u v b _ ih =>
    rcases List.mem_cons.mp hx with e | mem
    · subst x
      exact ⟨u::v::b,⟨rfl,endp,h⟩,nd,le_rfl⟩
    obtain ⟨uv,tail⟩ := List.isChain_cons_cons.mp h
    rw [List.getLast?_cons_cons] at endp
    obtain ⟨q,hq,nq,lq⟩ := ih v tail endp nd.tail mem
    exact ⟨q,hq,nq,lq.trans (le_add_of_nonneg_left (nn _ _ uv))⟩

theorem erase (nn : ∀ u v, a u v → 0 ≤ w u v) (h : route a s t p) :
    ∃ q, route a s t q ∧ q.Nodup ∧ cost w q ≤ cost w p ∧
      ((∀ u v, a u v → 0 < w u v) → cost w q = cost w p → q = p) := by
  classical
  induction p using List.twoStepInduction generalizing s with
  | nil => simp [route] at h
  | singleton u => exact ⟨[u],h,by simp,le_rfl,fun _ _ => rfl⟩
  | cons_cons u v b _ ih =>
    have e : u = s := Option.some.inj h.1
    subst s
    obtain ⟨uv,tb⟩ := List.isChain_cons_cons.mp h.2.2
    have tail : route a v t (v::b) := ⟨rfl,by simpa using h.2.1,tb⟩
    obtain ⟨q,hq,nq,lq,eq⟩ := ih v tail
    by_cases mem : u ∈ q
    · obtain ⟨r,hr,nr,lr⟩ := suffix_route nn hq.2.2 hq.2.1 nq mem
      have le := lr.trans lq
      refine ⟨r,hr,nr,le.trans (le_add_of_nonneg_left (nn _ _ uv)),?_⟩
      intro pos same
      rw [cost] at same
      exact ((le.trans_lt (lt_add_of_pos_left _ (pos _ _ uv))).ne same).elim
    · cases q with
      | nil => simp [route] at hq
      | cons i r =>
        have ei : i = v := Option.some.inj hq.1
        subst i
        refine ⟨u::v::r,⟨rfl,by rw [List.getLast?_cons_cons]; exact hq.2.1,
            List.isChain_cons_cons.mpr ⟨uv,hq.2.2⟩⟩,
          List.nodup_cons.mpr ⟨mem,nq⟩,add_le_add_right lq (w u v),?_⟩
        intro pos same
        exact congrArg (List.cons u) (eq pos (add_left_cancel same))

theorem unique_walk (pos : ∀ u v, a u v → 0 < w u v)
    (h : uniqueSimple a w s t p) {q : List V} (hq : route a s t q) (ne : q ≠ p) :
    cost w p < cost w q := by
  obtain ⟨r,hr,nr,lr,eq⟩ := erase (fun u v hu => (pos u v hu).le) hq
  by_cases e : r = p
  · subst r
    exact lt_of_le_of_ne lr fun he => ne (eq pos he).symm
  exact (h.2.2 _ hr nr e).trans_le lr

theorem minimum_walk (nn : ∀ u v, a u v → 0 ≤ w u v)
    (h : uniqueSimple a w s t p) {q : List V} (hq : route a s t q) :
    cost w p ≤ cost w q := by
  obtain ⟨r,hr,nr,lr,_⟩ := erase nn hq
  by_cases e : r = p
  · exact e ▸ lr
  exact (h.2.2 _ hr nr e).le.trans lr

end PathDiscrepancy.Ordered
