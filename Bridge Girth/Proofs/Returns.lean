import FiftyOne
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {k g m : Nat} {r : P} {x y : V}

/-- A simple chain with pairwise distinct labels, omitting the designated row. -/
def Chain (E : Edge P V) (r : P) (x y : V) (d : Nat) :=
  ∃ (v : Nat → V) (e : Nat → P), 0 < d ∧ v 0 = x ∧ v d = y ∧
    (∀ i, i < d → E (e i) (v i) (v (i+1))) ∧
    (∀ i, i < d → e i ≠ r) ∧
    (∀ i j, i < j → j < d → e i ≠ e j) ∧
    ∀ i j, i < j → j ≤ d → v i ≠ v j

/-- Orient each conflict from the later to the earlier incidence.
Count an endpoint pair once, regardless of how many routes it supports. -/
def Back (E : Edge P V) (g : Nat) (r : P) (x y : V) : Prop :=
  (∃ a b, E r y a ∧ E r a b ∧ E r b x) ∧
  ∃ d, d+3 ≤ g ∧ Chain E r x y d

def Long (E : Edge P V) (k g : Nat) (r : P) (x y : V) : Prop :=
  ∃ d, k ≤ d ∧ d < g ∧ Chain E r y x d

def conflict (E : Edge P V) (k g : Nat) (u v : P × V) : Prop :=
  u.1 = v.1 ∧ E u.1 v.2 u.2 ∧ (Back E g u.1 u.2 v.2 ∨ Long E k g u.1 u.2 v.2)

theorem closest (e : Nat → P)
    (duplicate : ¬ ∀ i j, i < j → j < m → e i ≠ e j) :
    ∃ i j, i < j ∧ j < m ∧ e i = e j ∧
      ∀ a b, i ≤ a → a < b → b ≤ j → b-a < j-i → e a ≠ e b := by
  have aux : ∀ n i j, i < j → j < m → e i = e j → j-i ≤ n →
      ∃ i j, i < j ∧ j < m ∧ e i = e j ∧
        ∀ a b, i ≤ a → a < b → b ≤ j → b-a < j-i → e a ≠ e b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i j lt hj eq le
      by_cases shorter : ∃ a b, i ≤ a ∧ a < b ∧ b ≤ j ∧ b-a < j-i ∧ e a = e b
      · obtain ⟨a,b,_,ab,bj,sm,same⟩ := shorter
        exact ih (b-a) (by omega) a b ab (by omega) same (Nat.le_refl _)
      exact ⟨i,j,lt,hj,eq,fun a b ia ab bj sm h => shorter ⟨a,b,ia,ab,bj,sm,h⟩⟩
  apply Classical.byContradiction
  intro no
  exact duplicate fun i j lt hj eq => no (aux _ i j lt hj eq (Nat.le_refl _))

theorem restrictedSafe (o : Orders E) (free : Free E All k)
    (K : P → V → Prop)
    (indep : ∀ u v, K u.1 u.2 → K v.1 v.2 → ¬ conflict E k g u v) :
    NoBypass (restrict E K) g := by
  intro l bound w
  obtain ⟨m,le,⟨r,v,e,z⟩,min⟩ := w.shortest
  have ord : Orders (restrict E K) := by
    refine ⟨fun h => o.irr h.1,fun a b => ⟨o.trans a.1 b.1,a.2.1,b.2.2⟩,?_⟩
    intro p x y u t h h' ne
    exact (o.compare h.1 h'.1 ne).imp (fun a => ⟨a,h.2.1,h'.2.2⟩)
      (fun a => ⟨a,h'.2.2,h.2.1⟩)
  have simpV := z.simple ord min
  by_cases nd : ∀ i j, i < j → j < m → e i ≠ e j
  · by_cases small : m < k
    · exact (free.restrictTo K) (by omega : m+1 ≤ k) ⟨z,simpV,nd⟩
    have h := z.river
    exact indep (r,v m) (r,v 0) h.2.2 h.2.1 ⟨rfl,h.1,.inr
      ⟨m,by omega,by omega,v,e,z.pos,rfl,rfl,fun i hi => (z.step i hi).1,z.diff,nd,simpV⟩⟩
  obtain ⟨i,j,lt,hj,eq,close⟩ := closest e nd
  have gap : Gap (restrict E K) 1 := fun _ _ _ _ hd _ _ => by omega
  obtain ⟨back,dist⟩ := z.repeatBound ord min gap lt hj eq
  have left := z.step i (by omega)
  rw [eq] at left
  have right := z.step j hj
  apply indep (e j,v (i+1)) (e j,v j) left.2.2 right.2.1
  refine ⟨rfl,o.trans right.1 (o.trans back.1 left.1),.inl
    ⟨⟨_,_,right.1,back.1,left.1⟩,j-(i+1),by omega,
      fun t => v (i+1+t),fun t => e (i+1+t),by omega,rfl,?_,?_,?_,?_,?_⟩⟩
  · simp [show i+1+(j-(i+1))=j by omega]
  · exact fun t h => (z.step _ (by omega)).1
  · exact fun t h => close _ _ (by omega) (by omega) (by omega) (by omega)
  · exact fun a b h h' => close _ _ (by omega) (by omega) (by omega) (by omega)
  exact fun a b h h' => simpV _ _ (by omega) (by omega)

end Bridge.Clean
