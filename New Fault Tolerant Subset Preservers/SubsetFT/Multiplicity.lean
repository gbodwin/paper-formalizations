import SubsetFT.Offshoot
namespace SubsetFT.Select
open Review Std Scale
variable {n L : Nat} {s t x : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l : Hit.V n} {a : A}

omit [Scale A] [LE A] in
theorem intact (q : route G w t s l a) (miss : x ∉ s::l) :
    route (cut G (.vertex x)) w t s l a := by
  induction l generalizing a s with
  | nil => simpa [route] using q
  | cons y l ih =>
    rw [route] at q ⊢
    obtain ⟨e,_,r,rfl⟩ := q
    have m : x ∉ y::l := fun h => miss (List.mem_cons_of_mem _ h)
    exact ⟨⟨e,fun h => miss (List.mem_cons.mpr (.inl h.symm)),
      fun h => m (List.mem_cons.mpr (.inl h.symm))⟩,_,ih r m,rfl⟩

/-- Any distinct short winner must hit the cheapest short winner's vertices
with its fault. Count paths, not (possibly many) failure indices. -/
theorem multiplicity (un : Unique G w) (s t : Fin n) (L : Nat) :
    ∃ D : Hit.Family n, D.length ≤ L+2 ∧
      ∀ x l, Pick (cut G (.vertex x)) w s t l → l.length ≤ L → l ∈ D := by
  classical
  let Q := fun (x : Fin n) a => Best (cut G (.vertex x)) w s t a ∧
    ∃ l : Hit.V n, route (cut G (.vertex x)) w t s l a ∧ l.length ≤ L
  by_cases ex : ∃ i, i ∈ List.finRange n ∧ ∃ c, Q i c
  · obtain ⟨x,_,d,⟨_,l,r,len⟩,least⟩ := minimum _ Q
      (fun _ _ c h => ⟨c,h,fun _ k => h.1.2 k.1.1⟩) ex
    have each : ∀ i, ∃ l, ∀ k, Pick (cut G (.vertex i)) w s t k → l = k := by
      intro i
      by_cases e : ∃ k, Pick (cut G (.vertex i)) w s t k
      · obtain ⟨k,h⟩ := e
        exact ⟨k,fun _ u => only un (cutSub _ _) h u⟩
      exact ⟨[],fun k h => False.elim (e ⟨k,h⟩)⟩
    refine ⟨l :: (s::l).map (fun i => Classical.choose (each i)),by simp;omega,?_⟩
    intro i k h m
    by_cases hit : i ∈ s::l
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,hit,Classical.choose_spec (each i) k h⟩))
    obtain ⟨b,u,z⟩ := h
    have live := intact (changeGraph (cutSub _ _) r) hit
    have e := le_antisymm (least i (List.mem_finRange _) b ⟨z,k,u,m⟩) (z.2 (list_to_walk live))
    subst d
    exact List.mem_cons.mpr (.inl (un (cutSub _ _) z u live))
  refine ⟨[],Nat.zero_le _,?_⟩
  rintro x l ⟨a,r,h⟩ len
  exact False.elim (ex ⟨x,List.mem_finRange _,a,h,l,r,len⟩)

/-- Last vertex of the heavy path containing each x. The only imported
combinatorial bound is the root-path intersection count from [7]. -/
def Intersections (B : Rel n) (lastQ : Fin n → Fin n) :=
  ∀ t, ∃ Z : Hit.V n, Z.length ≤ height n ∧ ∀ x, B x t → lastQ x ∈ Z

variable {p : Fin n → Fin n} {lastQ : Fin n → Fin n}
theorem perSource (pos : Positive G w) (un : Unique G w) (out : Out G (tree G p) w s)
    (hp : Intersections (Below G w s p) lastQ) (S : Hit.V n) (L : Nat) :
    ∃ C : List (Fin n × Fin n × Hit.V n), C.length ≤ S.length*(height n*(L+2)) ∧
      ∀ t, t ∈ S → ∀ x l k, Pick G w s t k → Pick (cut G (.vertex x)) w s t l →
        k ≠ l → l.length ≤ L → (t,lastQ x,l) ∈ C := by
  let F := fun t (C : List (Fin n × Fin n × Hit.V n)) =>
    ∀ x l k, Pick G w s t k → Pick (cut G (.vertex x)) w s t l →
        k ≠ l → l.length ≤ L → (t,lastQ x,l) ∈ C
  have each : ∀ t, ∃ C, C.length ≤ height n*(L+2) ∧ F t C := by
    intro t
    obtain ⟨Z,hz,wz⟩ := hp t
    obtain ⟨D,hd,wd⟩ := multiplicity un s t L
    refine ⟨(cross Z D).map (fun z => (t,z)),?_,?_⟩
    · rw [List.length_map,cross_len]
      exact Nat.mul_le_mul hz hd
    intro x l k a b ne le
    have xt := Directed.belongs (dV := true) pos out (changed un out a b ne)
    exact List.mem_map.mpr ⟨_,cross_mem.mpr ⟨wz x xt,wd x l b le⟩,rfl⟩
  obtain ⟨C,h,r⟩ := bundle S F _ each
  refine ⟨C,h,?_⟩
  intro t ht x l k a b ne le
  obtain ⟨_,sub,h⟩ := r t ht
  exact sub (h x l k a b ne le)

theorem claim22 (pos : Positive G w) (hp : Intersections (Below G w s p) lastQ)
    (S : Hit.V n) :
    ∃ D : List (Fin n × Fin n), D.length ≤ S.length*height n ∧
      ∀ t, t ∈ S → ∀ x, LCA (Below G w s p) x t (lastQ x) → (t,x) ∈ D := by
  classical
  let F := fun t (D : List (Fin n × Fin n)) =>
    ∀ x, LCA (Below G w s p) x t (lastQ x) → (t,x) ∈ D
  have each : ∀ t, ∃ D, D.length ≤ height n ∧ F t D := by
    intro t
    obtain ⟨Z,hz,wz⟩ := hp t
    have one : ∀ z, ∃ x, ∀ y, LCA (Below G w s p) y t z → x = y := by
      intro z
      by_cases h : ∃ x, LCA (Below G w s p) x t z
      · obtain ⟨x,h⟩ := h
        exact ⟨x,fun _ k => lca_unique pos h k⟩
      exact ⟨s,fun y k => False.elim (h ⟨y,k⟩)⟩
    refine ⟨Z.map (fun z => (t,Classical.choose (one z))),by simpa,?_⟩
    intro x h
    exact List.mem_map.mpr ⟨_,wz x h.1,congrArg (Prod.mk t) (Classical.choose_spec (one _) x h)⟩
  obtain ⟨D,h,r⟩ := bundle S F _ each
  refine ⟨D,h,?_⟩
  intro t ht x a
  obtain ⟨_,sub,h⟩ := r t ht
  exact sub (h x a)
end SubsetFT.Select
