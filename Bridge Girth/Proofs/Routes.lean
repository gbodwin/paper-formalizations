import Detour
set_option autoImplicit false
namespace Bridge.Clean

variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
    {r : P} {x y z : V} {G : V → V → Prop} {m n p a b A L : Nat}

def Route (G : V → V → Prop) (x y : V) (m : Nat) : Prop :=
  ∃ v : Nat → V, v 0 = x ∧ v m = y ∧ ∀ i, i < m → G (v i) (v (i+1))

theorem Route.single (e : G x y) : Route G x y 1 := by
  refine ⟨fun t => if t = 0 then x else y,rfl,rfl,?_⟩
  intro i h
  rw [show i = 0 by omega]; exact e

theorem Route.join {l : Nat} (u : Route G x y l) (w : Route G y z m) :
    Route G x z (l+m) := by
  obtain ⟨f,f0,f1,fe⟩ := u
  obtain ⟨g,g0,g1,ge⟩ := w
  let v := fun t => if t < l then f t else g (t-l)
  have left : ∀ i, i ≤ l → v i = f i := by
    intro i le
    by_cases lt : i < l
    · simp [v,lt]
    rw [show i = l by omega]
    simp [v,g0,f1]
  have right : ∀ i, l ≤ i → v i = g (i-l) :=
    fun _ h => by simp [v,Nat.not_lt.mpr h]
  refine ⟨v,(left 0 (Nat.zero_le _)).trans f0,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,g1]
  intro i hi
  by_cases lt : i < l
  · rw [left _ (by omega),left _ lt]
    exact fe i lt
  rw [right _ (by omega),right _ (by omega),show i+1-l=i-l+1 by omega]
  exact ge _ (by omega)

def unionNet (E : Edge P V) (x y : V) : Prop := ∃ q, NextEdge E q x y

noncomputable def ix (E : Edge P V) (s : Rows P V) (q : P) (x : V) :=
  pos s (along E) (q,x)

theorem Data.rise (d : Data E s ps vs) (e : E r x y) : ix E s r x < ix E s r y :=
  (rowSide d.sys).earlier (d.sys.support e).1 (y := (r,y)) ⟨rfl,e⟩

theorem Data.compareIx (d : Data E s ps vs) (hx : inc s r x) (hy : inc s r y)
    (le : ix E s r x ≤ ix E s r y) : x = y ∨ E r x y := by
  by_cases eq : x = y
  · exact .inl eq
  exact .inr ((d.sys.total hx hy eq).resolve_right (fun e => Nat.not_lt.mpr le (d.rise e)))

theorem Data.connect (d : Data E s ps vs) (e : E r x y)
    (bound : ix E s r y ≤ ix E s r x + n) :
    ∃ m, 0 < m ∧ m ≤ n ∧ Route (unionNet E) x y m := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    by_cases split : ∃ z, E r x z ∧ E r z y
    · obtain ⟨z,h,g⟩ := split
      have l := d.rise h
      have t := d.rise g
      obtain ⟨i,pi,li,u⟩ := ih (ix E s r z - ix E s r x) (by omega) h (by omega)
      obtain ⟨j,pj,lj,v⟩ := ih (ix E s r y - ix E s r z) (by omega) g (by omega)
      exact ⟨i+j,by omega,by omega,u.join v⟩
    have lt := d.rise e
    exact ⟨1,by decide,by omega,Route.single ⟨r,e,split⟩⟩

def listed (H : List (V × V)) (x y : V) := (x,y) ∈ H

/-- An unweighted preserver bound with rational stretch a/b. Every route
for a demanded pair is matched. A shortest one suffices. -/
def Preserver (n p a b A : Nat) : Prop :=
  ∀ (V : Type) (vs : List V) (G : V → V → Prop) (D : List (V × V)),
    vs.Nodup → vs.length ≤ n → (∀ x y, G x y → x ∈ vs ∧ y ∈ vs ∧ x ≠ y) →
    D.length ≤ p → (∀ d ∈ D, d.1 ∈ vs ∧ d.2 ∈ vs) →
    ∃ H : List (V × V), H.length ≤ A ∧ (∀ x y, listed H x y → G x y) ∧
      ∀ d ∈ D, ∀ l, Route G d.1 d.2 l → ∃ m, b*m ≤ a*l ∧ Route (listed H) d.1 d.2 m

/-- Group at most f p endpoint demands into f batches. Duplicates are harmless. -/
theorem Preserver.batch (bound : Preserver n p a b A)
    (vs : List V) (G : V → V → Prop) (nd : vs.Nodup) (size : vs.length ≤ n)
    (graph : ∀ x y, G x y → x ∈ vs ∧ y ∈ vs ∧ x ≠ y)
    (D : List (V × V)) (fit : ∀ d ∈ D, d.1 ∈ vs ∧ d.2 ∈ vs)
    {f : Nat} (room : D.length ≤ f*p) :
    ∃ H : List (V × V), H.length ≤ f*A ∧ (∀ x y, listed H x y → G x y) ∧
      ∀ d ∈ D, ∀ l, Route G d.1 d.2 l → ∃ m, b*m ≤ a*l ∧ Route (listed H) d.1 d.2 m := by
  induction f generalizing D with
  | zero =>
    have h : D = [] := List.eq_nil_of_length_eq_zero (by simpa using room)
    exact ⟨[],Nat.zero_le _,by simp [listed],by simp [h]⟩
  | succ f ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨H,lh,gh,h⟩ := bound V vs G (D.take p) nd size graph
      (by rw [List.length_take]; exact Nat.min_le_left _ _) (fun d hd => fit d (List.take_subset _ _ hd))
    obtain ⟨J,lj,gj,j⟩ := ih (D.drop p) (fun d hd => fit d (List.drop_subset _ _ hd))
      (by rw [List.length_drop]; omega)
    refine ⟨H++J,by rw [List.length_append,Nat.succ_mul]; omega,?_,?_⟩
    · intro x y e
      exact (List.mem_append.mp e).elim (gh x y) (gj x y)
    intro d hd l path
    rw [← List.take_append_drop p D] at hd
    rcases List.mem_append.mp hd with first|last
    · obtain ⟨m,le,v,v0,v1,w⟩ := h _ first l path
      exact ⟨m,le,v,v0,v1, fun i hi => List.mem_append.mpr (.inl (w i hi))⟩
    obtain ⟨m,le,v,v0,v1,w⟩ := j _ last l path
    exact ⟨m,le,v,v0,v1,fun i hi => List.mem_append.mpr (.inr (w i hi))⟩

end Bridge.Clean
