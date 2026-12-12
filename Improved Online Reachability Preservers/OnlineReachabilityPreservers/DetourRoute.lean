import OnlineReachabilityPreservers.FullSevenConstant

/-! Routes with explicit row lists. A route need not be simple in its vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {x y z : V} {a b : List I}

inductive Route (rows : I → List V) : V → V → List I → Prop
  | nil (x : V) : Route rows x x []
  | cons {i x y z a} : Before rows i x y → Route rows y z a → Route rows x z (i::a)

theorem Route.single {i : I} (step : Before rows i x y) : Route rows x y [i] :=
  .cons step (.nil _)

theorem Route.append (first : Route rows x y a) (last : Route rows y z b) :
    Route rows x z (a ++ b) := by
  induction first with
  | nil => exact last
  | cons step _ ih => exact .cons step (ih last)

theorem Route.lift {kept : I → List V} (r : Route kept x y a)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    Route rows x y a := by
  induction r with
  | nil => exact .nil _
  | @cons i _ _ _ _ step _ ih =>
    exact .cons (listBefore_of_sublist (ss i) (sub i) step) ih

theorem Route.active (r : Route rows x y a) {i : I} (mem : i ∈ a) : ∃ u, u ∈ rows i := by
  induction r with
  | nil => simp at mem
  | cons step _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,step.1⟩
    exact ih m

theorem Route.segment (v : ℕ → V) (r : ℕ → I) (s l : ℕ)
    (step : ∀ j, s ≤ j → j < s+l → Before rows (r j) (v j) (v (j+1))) :
    Route rows (v s) (v (s+l)) (List.ofFn fun j : Fin l => r (s+j.val)) := by
  induction l generalizing s with
  | zero => simp; exact .nil _
  | succ l ih =>
    rw [List.ofFn_succ]
    refine .cons (step s le_rfl (by omega)) ?_
    simpa only [Fin.val_succ,Nat.add_right_comm s 1 l, Nat.add_assoc,
      Nat.add_comm 1] using ih (s+1) (fun j hj h => step j (by omega) (by omega))

/-- Every step satisfies a condition on its row and arrival vertex. -/
inductive Guarded (rows : I → List V) (G : I → V → Prop) : V → V → List I → Prop
  | nil (x : V) : Guarded rows G x x []
  | cons {i x y z a} : (Before rows i x y ∧ G i y) → Guarded rows G y z a →
      Guarded rows G x z (i::a)

variable {G H : I → V → Prop}

theorem Guarded.append (first : Guarded rows G x y a) (last : Guarded rows G y z b) :
    Guarded rows G x z (a ++ b) := by
  induction first with
  | nil => exact last
  | cons step _ ih => exact .cons step (ih last)

theorem Guarded.route (r : Guarded rows G x y a) : Route rows x y a := by
  induction r with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step.1 ih

theorem Guarded.mono {kept : I → List V} (r : Guarded kept G x y a)
    (steps : ∀ ⦃i u v⦄, Before kept i u v → Before rows i u v)
    (imp : ∀ i v, G i v → H i v) : Guarded rows H x y a := by
  induction r with
  | nil => exact .nil _
  | cons step _ ih => exact .cons ⟨steps step.1,imp _ _ step.2⟩ ih

private theorem trace (r : Guarded rows G x y a) :
    ∃ v : ℕ → V, v 0 = x ∧ v a.length = y ∧
      (∀ j (h : j < a.length), Before rows a[j] (v j) (v (j+1)) ∧ G a[j] (v (j+1))) ∧
      ∀ j ≤ a.length, Guarded rows G x (v j) (a.take j) ∧ Guarded rows G (v j) y (a.drop j) := by
  induction r with
  | nil =>
    refine ⟨fun _ => _,rfl,rfl,by simp,fun _ _ => ?_⟩
    simp only [List.take_nil,List.drop_nil]
    exact ⟨.nil _,.nil _⟩
  | @cons i x y z a step tail ih =>
    obtain ⟨v,h0,he,along,split⟩ := ih
    refine ⟨fun j => Nat.casesOn j x v,rfl,he,?_,?_⟩
    · rintro (_|j) hj
      · change Before rows i x (v 0) ∧ G i (v 0); rwa [h0]
      · exact along j (by simpa using hj)
    · rintro (_|j) hj
      · exact ⟨.nil _,.cons step tail⟩
      obtain ⟨l,r⟩ := split j (by simpa using hj)
      exact ⟨.cons step l,r⟩

/-- Erasing vertex repetitions preserves the guard at every arrival. -/
theorem Guarded.exact_bridge {P : I} {k : ℕ} (r : Guarded rows G x y a)
    (nd : a.Nodup) (off : P ∉ a) (forward : Before rows P x y) (short : a.length+1 ≤ k) :
    ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, b.river = P ∧
      b.vertex 0 = x ∧ b.vertex (Fin.last (d+1)) = y ∧
      ∀ j, G (b.arc j) (b.vertex j.succ) := by
  classical
  let good (l : ℕ) := ∃ b : List I, b.length = l ∧ b.Nodup ∧ P ∉ b ∧ Guarded rows G x y b
  have ex : ∃ l, good l := ⟨_,a,rfl,nd,off,r⟩
  obtain ⟨b,len,one,avoid,path⟩ := Nat.find_spec ex
  have small : b.length+1 ≤ k := by
    have := Nat.find_min' ex (show good a.length from ⟨a,rfl,nd,off,r⟩)
    omega
  obtain ⟨v,start,last,along,split⟩ := trace path
  have unique (i j : ℕ) (lt : i < j) (endBound : j ≤ b.length) (same : v i = v j) : False := by
    have front := (split i (by omega)).1
    rw [same] at front
    have shorter := front.append (split j endBound).2
    have sub : (b.take i ++ b.drop j).Sublist b := by
      have h := (List.drop_sublist_drop_left b lt.le).append_left (b.take i)
      rwa [List.take_append_drop] at h
    have bound := Nat.find_min' ex (show good (b.take i ++ b.drop j).length from
      ⟨_,rfl,one.sublist sub,fun h => avoid (sub.subset h),shorter⟩)
    simp only [List.length_append,List.length_take,List.length_drop] at bound
    omega
  generalize eq : b.length = d at last small
  cases d with
  | zero => exact (listBefore_ne forward (start.symm.trans last)).elim
  | succ d =>
    let label (j : Fin (d+1)) : Fin b.length := ⟨j.val,by omega⟩
    let bridge : Bridge (Before rows) d := {
      vertex := fun i => v i.val
      arc := fun j => b.get (label j)
      river := P
      distinctVertices := by
        intro i j h
        rcases lt_trichotomy i.val j.val with lt|e|gt
        · exact (unique _ _ lt (by omega) h).elim
        · exact Fin.ext e
        exact (unique _ _ gt (by omega) h.symm).elim
      distinctArcs := fun i j h => Fin.ext (congrArg (fun u : Fin b.length => u.val) (one.get_inj_iff.mp h))
      river_ne_arc := fun j e => avoid (e.symm ▸ List.get_mem b (label j))
      riverStep := by simpa only [Fin.val_zero,Fin.val_last,start,last] using forward
      arcStep := fun j => (along j.val (by omega)).1
    }
    exact ⟨d,small,bridge,rfl,start,last,fun j => (along j.val (by omega)).2⟩

/-- Erasing vertex repetitions preserves the guard on the final arrival. -/
theorem Guarded.bridge {P : I} {k : ℕ} (r : Guarded rows G x y a)
    (nd : a.Nodup) (off : P ∉ a) (forward : Before rows P x y) (short : a.length+1 ≤ k) :
    ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d, b.river = P ∧ G (b.arc (Fin.last d)) y := by
  obtain ⟨d,small,bridge,river,_,last,guard⟩ := r.exact_bridge nd off forward short
  refine ⟨d,small,bridge,river,?_⟩
  rw [← last]
  exact guard (Fin.last d)

theorem Route.unrestricted (r : Route rows x y a) : Guarded rows (fun _ _ => True) x y a := by
  induction r with
  | nil => exact .nil _
  | cons step _ ih => exact .cons ⟨step,trivial⟩ ih

/-- Erase vertex repetitions before invoking the full bridge exclusion. -/
theorem Route.forbidden {P : I} {k : ℕ} (r : Route rows x y a)
    (nd : a.Nodup) (off : P ∉ a) (forward : Before rows P x y)
    (short : a.length+1 ≤ k) (free : BridgeFree (Before rows) k) : False := by
  obtain ⟨_,small,b,_⟩ := r.unrestricted.bridge nd off forward short
  exact (free small).false b

end OnlineReachabilityPreservers.Detour
