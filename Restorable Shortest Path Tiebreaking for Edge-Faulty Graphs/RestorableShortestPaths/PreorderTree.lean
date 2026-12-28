import RestorableShortestPaths.CoreOverlay
import Mathlib.Data.List.Nodup

/-! # Subtree counts and a dense numbering in a rooted network

The vertex list is a proof device. On the network only subtree lengths and
offsets are sent. The child order may be any fixed order of local ports.
-/

namespace RestorableShortestPaths.Distributed.Preorder

variable {V : Type*} [DecidableEq V]

structure Tree (V : Type*) where
  root : V
  parent : V → Option V
  depth : V → Nat
  kids : V → List V
  nodup : ∀ v, (kids v).Nodup
  child : ∀ u v, v ∈ kids u ↔ parent v = some u
  step : ∀ u v, parent v = some u → depth v = depth u+1
  top : ∀ v, parent v = none ↔ v = root
  zero : depth root = 0

def climb (T : Tree V) : Nat → V → V
  | 0,x => x
  | t+1,x => let u := climb T t x; (T.parent u).getD u

def order (T : Tree V) : Nat → V → List V
  | 0,v => [v]
  | t+1,v => v :: (T.kids v).flatMap (order T t)

omit [DecidableEq V] in
theorem ancestor (T : Tree V) {t : Nat} {u v : V} (hv : v ∈ order T t u) :
    ∃ k ≤ t, T.depth v = T.depth u+k ∧ climb T k v = u := by
  induction t generalizing u with
  | zero =>
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨0,le_rfl,by simp,rfl⟩
  | succ t ih =>
    rcases List.mem_cons.mp hv with rfl | hh
    · exact ⟨0,Nat.zero_le _,by simp,rfl⟩
    · obtain ⟨w,hw,hv⟩ := List.mem_flatMap.mp hh
      obtain ⟨k,hl,hd,hp⟩ := ih hv
      have he := (T.child u w).mp hw
      have hc := T.step _ _ he
      exact ⟨k+1,by omega,by omega,by simp [climb,hp,he]⟩

omit [DecidableEq V] in
theorem unique_order (T : Tree V) (t : Nat) (u : V) : (order T t u).Nodup := by
  induction t generalizing u with
  | zero => simp [order]
  | succ t ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hu
      obtain ⟨w,hw,hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨k,_,hd,_⟩ := ancestor T hu
      have he := T.step _ _ ((T.child u w).mp hw)
      omega
    · apply List.nodup_flatMap.mpr
      refine ⟨fun x _ => ih x,(T.nodup u).imp_of_mem ?_⟩
      intro x y hx hy hne z hz hz'
      obtain ⟨k,_,hd,he⟩ := ancestor T hz
      obtain ⟨l,_,hd',he'⟩ := ancestor T hz'
      have h₁ := T.step _ _ ((T.child u x).mp hx)
      have h₂ := T.step _ _ ((T.child u y).mp hy)
      have hkl : k = l := by omega
      exact hne (he.symm.trans (hkl ▸ he'))

omit [DecidableEq V] in
theorem extend (T : Tree V) {p v : V} (hp : T.parent v = some p) (H : Nat) (u : V)
    (hx : p ∈ order T H u) : v ∈ order T (H+1) u := by
  induction H generalizing u with
  | zero =>
    obtain rfl := List.mem_singleton.mp hx
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,(T.child _ _).mpr hp,List.mem_singleton_self _⟩)
  | succ H ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v,(T.child _ _).mpr hp,List.mem_cons_self⟩)
    · obtain ⟨w,hw,hx⟩ := List.mem_flatMap.mp hx
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w,hw,ih _ hx⟩)

omit [DecidableEq V] in
theorem listed (T : Tree V) (H : Nat) (v : V) (bound : T.depth v ≤ H) : v ∈ order T H T.root := by
  induction H generalizing v with
  | zero =>
    cases he : T.parent v with
    | none => simpa [order] using (T.top v).mp he
    | some u => have := T.step _ _ he;omega
  | succ H ih =>
    cases he : T.parent v with
    | none => rw [(T.top v).mp he];exact List.mem_cons_self
    | some u => have := T.step _ _ he;exact extend T he _ _ (ih _ (by omega))

def size (T : Tree V) : Nat → V → Nat
  | 0,_ => 1
  | t+1,v => 1+((T.kids v).map (size T t)).sum

omit [DecidableEq V] in
theorem size_eq (T : Tree V) (t : Nat) : size T t = fun v => (order T t v).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    simp only [size,order,ih,List.length_cons,List.length_flatMap,Nat.add_comm]

theorem population [Fintype V] (T : Tree V) (H : Nat) (bound : ∀ v, T.depth v ≤ H) :
    size T H T.root = Fintype.card V := by
  rw [size_eq]
  have he : (order T H T.root).toFinset = Finset.univ := Finset.ext (by simp [listed T H _ (bound _)])
  rw [← Finset.card_univ,← he,List.toFinset_card_of_nodup (unique_order ..)]

end RestorableShortestPaths.Distributed.Preorder

