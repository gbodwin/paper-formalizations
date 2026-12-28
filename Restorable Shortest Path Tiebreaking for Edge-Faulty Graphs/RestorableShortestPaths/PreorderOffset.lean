import RestorableShortestPaths.PreorderTree

namespace RestorableShortestPaths.Distributed.Preorder

variable {V : Type*} [DecidableEq V]

def before (sz : V → Nat) (x : V) : List V → Nat
  | [] => 0
  | y::ys => if x=y then 0 else sz y+before sz x ys

theorem split_flat (f : V → List V) (x : V) {xs : List V} (hx : x ∈ xs) :
    ∃ a b, xs.flatMap f = a ++ f x ++ b ∧ a.length = before (fun y => (f y).length) x xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    by_cases he : x=y
    · subst y;exact ⟨[],ys.flatMap f,by simp,by simp [before]⟩
    · obtain ⟨p,q,h,hp⟩ := ih ((List.mem_cons.mp hx).resolve_left he)
      exact ⟨f y++p,q,by simp only [List.flatMap_cons,h,List.append_assoc],by simp [before,he,hp]⟩

def offset (T : Tree V) (H : Nat) : Nat → V → Nat
  | 0,_ => 0
  | t+1,v => match T.parent v with
    | none => 0
    | some u => offset T H t u + 1 + before (size T (H-(T.depth u+1))) v (T.kids u)

theorem position (T : Tree V) {H : Nat} (bound : ∀ v, T.depth v ≤ H) (t : Nat) (v : V)
    (ht : T.depth v ≤ t) :
    ∃ a b, order T H T.root = a ++ order T (H-T.depth v) v ++ b ∧ a.length = offset T H t v := by
  induction t generalizing v with
  | zero =>
    have hp : T.parent v=none := by
      cases h : T.parent v with
      | none => rfl
      | some u => have := T.step _ _ h;omega
    obtain rfl := (T.top v).mp hp
    exact ⟨[],[],by simp [T.zero],rfl⟩
  | succ t ih =>
    cases hp : T.parent v with
    | none =>
      obtain rfl := (T.top v).mp hp
      exact ⟨[],[],by simp [T.zero],by simp [offset,hp]⟩
    | some u =>
      have hd := T.step u v hp
      have hh := bound v
      have hsize : H-T.depth u=(H-T.depth v)+1 := by omega
      obtain ⟨p,q,hp₁,hl⟩ := ih u (by omega)
      obtain ⟨a,b,he,ha⟩ := split_flat (order T (H-T.depth v)) v ((T.child u v).mpr hp)
      refine ⟨p++u::a,b++q,?_,?_⟩
      · rw [hp₁,hsize,order,he]
        simp [List.append_assoc]
      · simp only [offset,hp,List.length_append,List.length_cons,hl,ha,← hd,size_eq]
        omega

omit [DecidableEq V] in
theorem first (T : Tree V) (t : Nat) (v : V) : ∃ rest, order T t v = v::rest := by
  cases t <;> exact ⟨_,rfl⟩

theorem at_offset (T : Tree V) {H : Nat} (bound : ∀ v, T.depth v ≤ H) (v : V) :
    (order T H T.root)[offset T H H v]? = some v := by
  obtain ⟨a,b,he,hl⟩ := position T bound H v (bound v)
  obtain ⟨r,hr⟩ := first T (H-T.depth v) v
  rw [← hl,he,hr,List.append_assoc,List.getElem?_append_right (by omega : a.length ≤ a.length)]
  simp

theorem offset_lt [Fintype V] (T : Tree V) {H : Nat} (bound : ∀ v, T.depth v ≤ H) (v : V) :
    offset T H H v < Fintype.card V := by
  have h := at_offset T bound v
  have le : offset T H H v < (order T H T.root).length := by
    by_contra! hle
    rw [List.getElem?_eq_none hle] at h
    contradiction
  have he := population T H bound
  rw [size_eq] at he
  exact he ▸ le

def address [Fintype V] (T : Tree V) (H : Nat) (bound : ∀ v, T.depth v ≤ H) (v : V) : Fin (Fintype.card V) :=
  ⟨offset T H H v,offset_lt T bound v⟩

theorem address_bijective [Fintype V] (T : Tree V) (H : Nat) (bound : ∀ v, T.depth v ≤ H) :
    Function.Bijective (address T H bound) := by
  have inj : Function.Injective (address T H bound) := by
    intro x y he
    have h := congrArg Fin.val he
    change offset T H H x = offset T H H y at h
    have hh := at_offset T bound x
    rw [h,at_offset T bound y] at hh
    exact (Option.some.inj hh).symm
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp⟩

end RestorableShortestPaths.Distributed.Preorder

