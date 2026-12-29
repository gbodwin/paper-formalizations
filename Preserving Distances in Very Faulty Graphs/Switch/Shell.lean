import Obstacle.Ownership
set_option synthInstance.maxSize 8192
namespace VeryFaulty.Unit.Switch
open Sum Finset Corridor
variable {V I J S T R : Type} {l g d : ℕ}

def Fixed (K : (R → Bool) → Edges V) :=
  ∀ x y, (∀ z, (x,y) ∈ K z ↔ (x,y) ∈ K (fun _ => true)) ∨
    ∃ r, ∀ z, (x,y) ∈ K z ↔ z r = true

theorem Fixed.prune {K : (R → Bool) → Edges V} (f : Fixed K) :
    ∃ O : R → Edges V, K = pruning (K (fun _ => true)) O ∧
      (∀ r, O r ⊆ K (fun _ => true)) ∧ ∀ r s, r ≠ s → Disjoint (O r) (O s) := by
  classical
  let M := fun (r : R) (p : V × V) => ∀ z, p ∈ K z ↔ z r = true
  have uniq {p r s} (a : M r p) (b : M s p) : r = s := by
    simpa using (a (fun t => decide (t = s))).mp ((b _).mpr (by simp))
  refine ⟨_,AB.remove_eq K M ?_,fun _ => filter_subset _ _,?_⟩
  · rintro z ⟨x,y⟩
    constructor
    · intro p
      refine ⟨?_,fun r a => (a z).mp p⟩
      rcases f x y with h|⟨_,h⟩
      · exact (h z).mp p
      · exact (h _).mpr rfl
    · rintro ⟨a,b⟩
      rcases f x y with h|⟨r,h⟩
      · exact (h z).mpr a
      · exact (h z).mpr (b r h)
  · exact fun _ _ ne => disjoint_left.mpr fun _ a b =>
      ne (uniq (mem_filter.mp a).2 (mem_filter.mp b).2)

structure Shell (S T I J V : Type) where
  a : I → S
  b : J → T
  x : I → V
  y : J → V

namespace Shell
variable (B : Shell S T I J V) (H : Edges V)
abbrev N (S T I J V : Type) (g : ℕ) := Node ((S ⊕ T) ⊕ V) (I ⊕ J) g
abbrev left (s : S) : N S T I J V g := inl (inl (inl s))
abbrev right (t : T) : N S T I J V g := inl (inl (inr t))
abbrev len (l g : ℕ) := g+1+l+(g+1)
def links : Links ((S ⊕ T) ⊕ V) (I ⊕ J) where
  src := Sum.elim (fun i => inl (inl (B.a i))) (fun j => inr (B.y j))
  dst := Sum.elim (fun i => inr (B.x i)) (fun j => inl (inr (B.b j)))
  useD _ := True
  turn
    | inr u,inr v => (u,v) ∈ H
    | _,_ => False

variable [Fintype V] [Fintype S] [Fintype T] [Fintype I] [Fintype J]
noncomputable abbrev graph (g : ℕ) := Corridor.graph (B.links H) g
theorem clean (c : Clean H) : Clean (B.graph H g) := by
  apply Corridor.clean
  · rintro (_|_) (_|_) <;> simp only [links] <;> first | exact fun a => c a | simp
  · rintro (_|_) _ <;> simp [links]

theorem fixed {K : (R → Bool) → Edges V} (f : Fixed K) :
    Fixed (fun z => B.graph (K z) g) := by
  rintro ((_ | _) | ⟨_,_⟩) ((_ | _) | ⟨_,_⟩) <;>
    simp only [graph,Corridor.mem,Arc,links] <;> first | exact f _ _ | exact .inl fun _ => trivial

theorem short (hg : 0 < g) (i : I) (j : J) (p : Walk H one (B.x i) (B.y j) l) :
    Walk (B.graph H g) one (left (B.a i)) (right (B.b j)) (len l g) := by
  let A := B.links H
  have middle : Walk (B.graph H g) one (inl (inr (B.x i))) (inl (inr (B.y j))) l := by
    apply walk_map p (fun v => inl (inr v))
    exact fun _ _ e => (mem A).mpr e
  exact ((along A hg (inl i) trivial).append middle).append (along A hg (inr j) trivial)

theorem bound (sep : Separated H B.x B.y l) (s : S) (t : T) (hd : d ≤ g)
    (far : ∀ i j, B.a i = s → B.b j = t → Far H (B.x i) (B.y j) (l+d)) :
    Far (B.graph H g) (left s) (right t) (len l g+d) := by
  classical
  let off := fun u : S => if u = s then 0 else d
  let endp := fun u : T => if u = t then d else 0
  let P := fun v a => a = l+d ∨ ∃ i b, Walk H one (B.x i) v b ∧ off (B.a i) + b = a
  have ex (v) : ∃ a, P v a := ⟨l+d,.inl rfl⟩
  let φ := fun v => Nat.find (ex v)
  have spec (v) : P v (φ v) := Nat.find_spec (ex v)
  have cap (v) : φ v ≤ l+d := Nat.find_min' (ex v) (.inl rfl)
  have low (i) : φ (B.x i) ≤ off (B.a i) :=
    Nat.find_min' (ex _) (.inr ⟨i,0,.nil,rfl⟩)
  have high (j) : l+endp (B.b j) ≤ φ (B.y j) := by
    rcases spec (B.y j) with h|⟨i,b,p,h⟩
    · unfold endp; split <;> omega
    have := sep i j b p
    by_cases hj : B.b j = t
    · simp [endp,hj]
      by_cases hi : B.a i = s
      · have := far i j hi hj b p; omega
      · simp [off,hi] at h; omega
    · simp [endp,hj]; omega
  have hp : Feasible H one φ := by
    intro x y he
    constructor
    · rcases spec x with h|⟨u,b,p,h⟩
      · have := cap y; omega
      exact Nat.find_min' (ex _) (.inr ⟨u,_,p.forward he,by rw [← add_assoc,h]⟩)
    · rcases spec y with h|⟨u,b,p,h⟩
      · have := cap x; omega
      exact Nat.find_min' (ex _) (.inr ⟨u,_,p.backward he,by rw [← add_assoc,h]⟩)
  let z : (S ⊕ T) ⊕ V → ℕ := Sum.elim (Sum.elim off (fun u => len l g + endp u))
    (fun v => g+1+φ v)
  have h : Feasible (B.graph H g) one (interpolate (B.links H) z) := by
    apply Corridor.extend
    · rintro (_|_) (_|_) he <;> simp only [links] at he
      have := hp he
      simp only [one] at this; simp only [z,Sum.elim_inr]; omega
    · rintro (i|j) _ <;> simp only [links,z,Sum.elim_inr,Sum.elim_inl,len]
      · have := low i
        have : off (B.a i) ≤ d := by unfold off; split <;> omega
        omega
      · have := high j
        have := cap (B.y j)
        omega
  intro a w
  simpa [left,right,interpolate,z,off,endp] using potential h w

theorem sep (sep : Separated H B.x B.y l) :
    Separated (B.graph H g) left right (len l g) :=
  fun s t => B.bound H sep s t (Nat.zero_le g) (fun i j _ _ => sep i j)

end Shell
end VeryFaulty.Unit.Switch
