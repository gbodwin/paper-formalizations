import Corridors
set_option autoImplicit false
namespace Bridge.Clean
variable {Y : Type} {R : Y → Y → Prop} {x y : Y} {H : Nat}

def stair (R : Y → Y → Prop) : Nat → Y → Prop
  | 0, _ => True
  | d+1, y => ∃ x, R x y ∧ stair R d x

/-- Cap the number of preceding steps at H, without well-foundedness assumptions. -/
theorem stairMax (R : Y → Y → Prop) (H : Nat) (x : Y) :
    ∃ i, i ≤ H ∧ stair R i x ∧ ∀ j, j ≤ H → stair R j x → j ≤ i := by
  induction H with
  | zero => exact ⟨0,by omega,trivial,fun _ h _ => h⟩
  | succ H ih =>
    by_cases a : stair R (H+1) x
    · exact ⟨_,Nat.le_refl _,a,fun _ h _ => h⟩
    obtain ⟨i,b,c,d⟩ := ih
    refine ⟨i,by omega,c,?_⟩
    intro j h g
    have ne : j ≠ H+1 := fun eq => a (eq ▸ g)
    exact d _ (by omega) g

noncomputable def stairLevel (R : Y → Y → Prop) (H : Nat) (x : Y) :=
  Classical.choose (stairMax R H x)

theorem stairStrict (a : R x y) (b : stairLevel R H x < H) :
    stairLevel R H x < stairLevel R H y :=
  (Classical.choose_spec (stairMax R H y)).2.2 _ b
    ⟨_,a,(Classical.choose_spec (stairMax R H x)).2.1⟩

theorem stairSmall (g : ¬ stair R H x) : stairLevel R H x < H := by
  have h : stairLevel R H x ≤ H ∧ stair R (stairLevel R H x) x :=
    ⟨(Classical.choose_spec (stairMax R H x)).1,(Classical.choose_spec (stairMax R H x)).2.1⟩
  exact Nat.lt_of_le_of_ne h.1 (fun e => g (e ▸ h.2))

variable {P V X : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
  {k C n p T I : Nat} {l : List X} {f : V → X}

def wide (E : Edge P V) (l : List X) (f : V → X) (L : Nat) (q : P) (x y : V) :=
  E q x y ∧ L < (channel E l f x y).length

noncomputable def deep (s : Rows P V) (R : Edge P V) (H : Nat) :=
  count s (fun z => stair (R z.1) H z.2)

/-- Both orientations of depth can be used. Every short layer is retained
as a whole before the weighted sampling step. -/
theorem shallowBound (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (best : InfiniteMax false n p I)
    (hk : 1 ≤ k) (log : n ≤ 2^k) (nd : l.Nodup) (fits : ∀ x ∈ vs, f x ∈ l)
    (sep : separate E f) (D : Edge P V)
    (orient : ∀ q x y, wide E l f (C*k) q x y → D q x y ∨ D q y x) (H : Nat) :
    count s (fun z => ¬ stair (D z.1) H z.2) ≤ H * (2*2^(C+3)*I) := by
  let level := fun z : P × V => stairLevel (D z.1) H z.2
  let u := select s (fun z => ¬ stair (D z.1) H z.2)
  have bound : u.length ≤ (List.range H).length * (2*2^(C+3)*I) := by
    apply capacity u level _ _
    · intro x hx
      exact List.mem_range.mpr (stairSmall (sel.mp hx).2)
    intro i hi
    have lt := List.mem_range.mp hi
    apply Nat.le_trans (mono sub (P := fun z => level z = i))
    apply channelBound (C := C) data free np nv best hk log nd fits sep (fun q x => level (q,x) = i)
    rintro q x y ⟨a,b,c⟩
    change stairLevel (D q) H x = i at b
    change stairLevel (D q) H y = i at c
    apply Nat.le_of_not_lt
    intro h
    rcases orient q x y ⟨a,h⟩ with g|g
    · have := stairStrict (H := H) g (by omega); omega
    have := stairStrict (H := H) g (by omega); omega
  rw [List.length_range] at bound
  exact bound

theorem depthBound (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (best : InfiniteMax false n p I)
    (hk : 1 ≤ k) (log : n ≤ 2^k) (nd : l.Nodup) (fits : ∀ x ∈ vs, f x ∈ l)
    (sep : separate E f) (C H : Nat) :
    s.length ≤ H * (2*2^(C+3)*I) + deep s (wide E l f (C*k)) H := by
  have h := shallowBound (C := C) data free np nv best hk log nd fits sep
    (wide E l f (C*k)) (fun _ _ _ a => .inl a) H
  rw [← part s (fun z => stair (wide E l f (C*k) z.1) H z.2),Nat.add_comm]
  exact Nat.add_le_add_right h _

theorem stairComparison (data : Data E s ps vs) (free : Free E All k)
    (np : ps.length = p) (nv : vs.length = n) (size : s.length = T)
    (opt : Maximum false n p k T) (best : InfiniteMax false n p I)
    (hk : 1 ≤ k) (log : n ≤ 2^k) (C H : Nat)
    (thin : 2*deep s (wide E vs id (C*k)) H ≤ T) :
    I ≤ T ∧ T ≤ 2*(H*(2*2^(C+3)*I)) := by
  have := depthBound data free np nv best hk log data.vertices (f := id)
    (fun _ a => a) (fun _ _ _ _ e => e) C H
  exact ⟨lowerInfinite opt best,by omega⟩

end Bridge.Clean
