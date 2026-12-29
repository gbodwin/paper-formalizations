import SubsetFT.Distant
namespace SubsetFT.Sharp
open Rect Directed
variable {n a b D : Nat} {G R T : Rel n} {s t u v x y : Fin n} {p : Fin n → Fin n}
variable {f : Fault n}

open Classical in
noncomputable def level (G : Rel n) (s v : Fin n) :=
  if h : ∃ a, Best G (unit n) s v a then Classical.choose h else 0

theorem rank (h : Best G (unit n) s v a) : level G s v = a := by
  unfold level
  split
  · rename_i e
    exact (Classical.choose_spec e).unique h
  · rename_i bad
    exact False.elim (bad ⟨_,h⟩)

theorem onPath (h : Below G (unit n) s p x t) :
    ∃ b, Best G (unit n) s x (level G s x) ∧ Best G (unit n) x t b ∧
      Best G (unit n) s t (level G s x + b) := by
  obtain ⟨a,b,u,q,k⟩ := h
  rw [rank u]
  exact ⟨_,u,k.right u.1 (q.mono (fun _ _ e => e.1)),k⟩

theorem level_eq (h : Below G (unit n) s p x y) (eq : level G s x = level G s y) :
    x = y := by
  obtain ⟨a,b,u,q,k⟩ := h
  rw [rank u,rank k] at eq
  exact walkZero (positive _) q (by omega)

theorem inject (h : Below G (unit n) s p x t) (k : Below G (unit n) s p y t)
    (eq : level G s x = level G s y) : x = y := by
  rcases h.compare k with a|b
  · exact level_eq a eq
  · exact (level_eq b eq.symm).symm

/-- An inexpensive endpoint with an original shortest route still available. -/
def Ready (G T : Rel n) (s v : Fin n) (f : Fault n) (D : Nat) :=
  ∃ d, Best G (unit n) s v d ∧ d ≤ D ∧ Walk (cut T f) (unit n) s v d

theorem before (out : Out G T (unit n) s) (mark : Marker f x)
    (sx : Best G (unit n) s x a) (sy : Best G (unit n) s y b) (lt : b < a) :
    Ready G T s y f a := by
  refine ⟨_,sy,Nat.le_of_lt lt,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,l,_,eq⟩ := split_walk (out.2 sy) (fun i j e miss =>
    mark i j (fun z => miss ⟨e,z⟩)) no
  have := sx.2 (l.mono out.1)
  omega

def Rear (G R : Rel n) (v t : Fin n) (f : Fault n) (D : Nat) :=
  ∃ d, Best G (unit n) v t d ∧ d ≤ D ∧ Walk (cut R f) (unit n) v t d

/-- The graph common to every relevant failure excludes all ancestors of t.
The equal-level case is essential for an arc entering the failed head. -/
theorem offSpine (out : Out G (tree G p) (unit n) s) (back : InTree G R (unit n) t)
    (sx : Best G (unit n) s x a) (xt : Best G (unit n) x t b)
    (st : Best G (unit n) s t (a+b)) {dV : Bool}
    (liveX : dV = true → y ≠ x)
    (pre : ¬Ready G (tree G p) s y (fault p dV x) a)
    (post : ¬Rear G R y t (fault p dV x) b) :
    ¬Below G (unit n) s p y t := by
  intro hy
  obtain ⟨c,sy,yt,st'⟩ := onPath hy
  have eq := st.unique st'
  have lo : a ≤ level G s y := Nat.le_of_not_gt (fun lt =>
    pre (before out (atHead p dV x) sx sy lt))
  apply post
  refine ⟨_,yt,by omega,?_⟩
  by_cases same : y = x
  · subst y
    cases dV
    · exact noReturn (positive _) back.1 (back.2 yt) yt (p x)
    · exact False.elim (liveX rfl rfl)
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,l,r,len⟩ := split_walk (back.2 yt) (fun i j e miss =>
    atHead p dV x i j (fun z => miss ⟨e,z⟩)) no
  have := xt.2 (r.mono back.1)
  exact same (walkZero (positive _) l (by omega))

/-- Bounded trimming with one additional unit connector. -/
theorem clipped (P : Fin n → Prop) (H : Rel n)
    (easy : ∀ y, P y → ∃ d, Walk H (unit n) s y d ∧ d ≤ D ∧
      ∀ a, Walk G (unit n) s y a → d ≤ a)
    (q : Walk G (unit n) s t a) :
    ∃ (u : Fin n) (b c : Nat) (i j : Fin n),
      Walk (fun x y => H x y ∨ (G x y ∧ x = i ∧ y = j)) (unit n) s u b ∧
      Walk (avoid G P) (unit n) u t c ∧ b+c ≤ a ∧ b ≤ D+1 := by
  induction q with
  | nil => exact ⟨s,0,0,s,s,.nil,.nil,Nat.le_refl _,Nat.zero_le _⟩
  | @step x y d q e ih =>
    by_cases hy : P y
    · obtain ⟨b,hb,le,k⟩ := easy y hy
      exact ⟨y,b,0,y,y,hb.mono (fun _ _ h => .inl h),.nil,k _ (.step q e),by omega⟩
    by_cases hx : P x
    · obtain ⟨b,hb,le,k⟩ := easy x hx
      exact ⟨y,_,0,x,y,.step (hb.mono (fun _ _ h => .inl h)) (.inr ⟨e,rfl,rfl⟩),
        .nil,Nat.succ_le_succ (k _ q),Nat.succ_le_succ le⟩
    obtain ⟨u,b,c,i,j,l,r,le,k⟩ := ih
    exact ⟨u,b,_,i,j,l,.step r ⟨e,hx,hy⟩,by simp [unit]; omega,k⟩
end SubsetFT.Sharp
