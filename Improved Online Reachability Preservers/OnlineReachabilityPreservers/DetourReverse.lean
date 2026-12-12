import OnlineReachabilityPreservers.DetourLayer

/-! Reverse part of a short directed cycle, using a separate restriction for each step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows mid kept : I → List V} {h t : ℕ}

/-- The return route avoids the entire complementary part of the cycle. -/
def Reverses (rows kept : I → List V) (h t : ℕ) : Prop :=
  ∀ ⦃x y a b⦄, Route kept x y a → Route kept y x b → (a ++ b).Nodup →
    (a ++ b).length ≤ h+1 → a.length ≤ t →
    ∃ c, Route rows y x c ∧ c.Nodup ∧ c.length ≤ a.length*(h+1) ∧
      ∀ i ∈ b, i ∉ c

private theorem rotate {i : I} {a b : List I} (nd : (i :: (a ++ b)).Nodup) :
    (a ++ (b ++ [i])).Nodup := by
  rw [← List.append_assoc,List.nodup_append_comm]
  exact nd

/-- Limit the destinations of reverse routes. The bound is needed
only when the row being reversed is itself allowed at every destination. -/
def GuardLayer (rows kept : I → List V) (h : ℕ) (G : I → V → Prop) : Prop :=
  ∀ ⦃i x y a⦄, Before kept i x y → Route kept y x a →
    a.Nodup → i ∉ a → a.length ≤ h → (∀ v, G i v) →
    ∃ b, Guarded rows G y x b ∧ b.Nodup ∧ b.length ≤ h+1 ∧
      ∀ j ∈ b, j = i ∨ kept j = []

def GuardReverses (rows kept : I → List V) (h t : ℕ) (G : I → V → Prop) : Prop :=
  ∀ ⦃x y a b⦄, Route kept x y a → Route kept y x b → (a ++ b).Nodup →
    (a ++ b).length ≤ h+1 → a.length ≤ t → (∀ i ∈ a, ∀ v, G i v) →
    ∃ c, Guarded rows G y x c ∧ c.Nodup ∧ c.length ≤ a.length*(h+1) ∧
      ∀ i ∈ b, i ∉ c

theorem GuardLayer.extend {G : I → V → Prop} (cut : GuardLayer rows mid h G) (prev : GuardReverses mid kept h t G)
    (ss : ∀ i, (rows i).Nodup) (part : ∀ i, (mid i).Sublist (rows i))
    (sub : ∀ i, (kept i).Sublist (mid i)) : GuardReverses rows kept h (t+1) G := by
  intro x y a b front back nd size len good
  cases front with
  | nil => exact ⟨[],.nil _,by simp,by simp,by simp⟩
  | @cons i x z y a step tail =>
    have split := List.nodup_cons.mp (show (i :: (a ++ b)).Nodup from nd)
    have sm (j) := (part j).nodup (ss j)
    have st : Before mid i x z := listBefore_of_sublist (sm i) (sub i) step
    have around := (tail.append back).lift sm sub
    simp only [List.length_append,List.length_cons] at size len
    obtain ⟨first,rev,one,short,support⟩ :=
      cut st around split.2 split.1 (by simp only [List.length_append]; omega) (good i (by simp))
    obtain ⟨rest,r,two,bound,off⟩ :=
      prev tail (back.append (.single step)) (rotate nd)
        (by simp only [List.length_append,List.length_singleton]; omega) (by omega)
        (fun j m => good j (List.mem_cons_of_mem _ m))
    have notDead {j} (m : j ∈ first) (live : ∃ u, u ∈ mid j) : j = i := by
      rcases support j m with eq|dead
      · exact eq
      obtain ⟨u,hu⟩ := live
      simp [dead] at hu
    have lifted : Guarded rows G y z rest :=
      r.mono (fun {j _ _} e => listBefore_of_sublist (ss j) (part j) e) (fun _ _ => id)
    refine ⟨_,lifted.append rev,List.nodup_append.mpr ⟨two,one,?_⟩,?_,?_⟩
    · rintro j hj k hk rfl
      have eq := notDead hk (r.route.active hj)
      exact off j (List.mem_append.mpr (.inr (List.mem_singleton.mpr eq))) hj
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add bound short
    · intro j hj both
      rcases List.mem_append.mp both with old|new
      · exact off j (List.mem_append.mpr (.inl hj)) old
      have eq := notDead new ((back.lift sm sub).active hj)
      exact split.1 (List.mem_append.mpr (.inr (eq ▸ hj)))

private theorem Layer.extend (cut : Layer rows mid h) (prev : Reverses mid kept h t)
    (ss : ∀ i, (rows i).Nodup) (part : ∀ i, (mid i).Sublist (rows i))
    (sub : ∀ i, (kept i).Sublist (mid i)) : Reverses rows kept h (t+1) := by
  let G : I → V → Prop := fun _ _ => True
  have one : GuardLayer rows mid h G := by
    intro i x y a xy trail nd off len _
    obtain ⟨b,r,s,n,d⟩ := cut xy trail nd off len
    exact ⟨b,r.unrestricted,s,n,d⟩
  have many : GuardReverses mid kept h t G := by
    intro x y a b f r nd bound len _
    obtain ⟨c,u,s,n,d⟩ := prev f r nd bound len
    exact ⟨c,u.unrestricted,s,n,d⟩
  intro x y a b f r nd bound len
  obtain ⟨c,u,s,n,d⟩ := one.extend many ss part sub f r nd bound len (fun _ _ _ => trivial)
  exact ⟨c,u.route,s,n,d⟩

theorem reverse_layers [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) (t : ℕ) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*h)^t*∑ i, (kept i).length ∧ Reverses rows kept h t := by
  induction t generalizing rows with
  | zero =>
    refine ⟨rows,fun _ => List.Sublist.refl _,by simp,?_⟩
    intro x y a b r _ _ _ empty
    cases r with
    | nil => exact ⟨[],.nil _,by simp,by simp,by simp⟩
    | cons => simp at empty
  | succ t ih =>
    obtain ⟨mid,part,first,cut⟩ := layer_exists rows ss pos
    obtain ⟨out,sub,next,prev⟩ := ih mid (fun i => (part i).nodup (ss i))
    refine ⟨out,fun i => (sub i).trans (part i),?_,cut.extend prev ss part sub⟩
    rw [pow_succ',mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ next)

/-- Exclude cycles on at most h+1 distinct rows. The vertices along the
off-row portion need not be distinct. -/
def NoCycle (rows : I → List V) (h : ℕ) : Prop :=
  ∀ ⦃i x y a⦄, Before rows i x y → Route rows y x a →
    a.Nodup → i ∉ a → a.length ≤ h → False

theorem Reverses.noCycle (rev : Reverses rows kept h h)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h*(h+1)+1)) : NoCycle kept h := by
  intro i x y a xy route simple avoid size
  have nd : (a ++ [i]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨avoid,simple⟩)
  obtain ⟨c,r,one,short,off⟩ := rev route (.single xy) nd (by simpa using size) size
  exact r.forbidden one (off i (by simp)) (listBefore_of_sublist (ss i) (sub i) xy)
    (Nat.succ_le_succ (short.trans (Nat.mul_le_mul_right _ size))) free

theorem eliminate_cycles [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h)
    (free : BridgeFree (Before rows) (h*(h+1)+1)) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*h)^h*∑ i, (kept i).length ∧ NoCycle kept h := by
  obtain ⟨kept,sub,mass,rev⟩ := reverse_layers rows ss pos h
  exact ⟨kept,sub,mass,rev.noCycle ss sub free⟩

end OnlineReachabilityPreservers.Detour
