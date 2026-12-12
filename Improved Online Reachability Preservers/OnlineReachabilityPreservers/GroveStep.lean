import OnlineReachabilityPreservers.GroveSigns

/-! A source of maximum rank has only leaves as its children. Process two
children together, or process the source and its only child together. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Grove
open Finset Equiv
variable {V : Type*} [Fintype V] [LinearOrder V] {E : V → V → Prop}

def Step (s : V → V → Bool) (E : V → V → Prop) (A : Finset V) :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ c : V, ∃ P : Perm V → Prop, Cheap P ∧
    ∀ x ∈ A, ∀ y ∈ A, E x y → (x = u ∨ x = v ∨ y = u ∨ y = v) →
      (x = c ∨ y = c) ∧ ∀ f, P f → Rise s f x y

theorem step (s : V → V → Bool) (A : Finset V) (rank : V → ℕ) (inc : ∀ x y, E x y → rank x < rank y)
    (single : ∀ x y z, E x z → E y z → x = y)
    (hit : ∃ x ∈ A, ∃ y ∈ A, E x y) : Step s E A := by
  classical
  let B := A.filter fun x => ∃ y ∈ A, E x y
  have nonempty : B.Nonempty := by
    obtain ⟨x,on,h⟩ := hit
    exact ⟨x,mem_filter.mpr ⟨on,h⟩⟩
  obtain ⟨a,m,high⟩ := exists_max_image B rank nonempty
  obtain ⟨ma,b,mb,ab⟩ := mem_filter.mp m
  have leaf {v w} (mv : v ∈ A) (mw : w ∈ A) (av : E a v) (vw : E v w) : False :=
    (inc a v av).not_ge (high v (mem_filter.mpr ⟨mv,w,mw,vw⟩))
  have diff : a ≠ b := fun e => (inc _ _ ab).ne (congrArg rank e)
  by_cases second : ∃ d ∈ A, E a d ∧ b ≠ d
  · obtain ⟨d,md,ad,bd⟩ := second
    have ne : a ≠ d := fun e => (inc _ _ ad).ne (congrArg rank e)
    refine ⟨b,mb,d,md,bd,a,_,fork s diff ne bd,?_⟩
    intro x mx y my xy touch
    rcases touch with rfl|rfl|rfl|rfl
    · exact (leaf mx my ab xy).elim
    · exact (leaf mx my ad xy).elim
    · have e := single _ _ _ xy ab
      exact ⟨.inl e,fun f ok => e.symm ▸ ok.1⟩
    have e := single _ _ _ xy ad
    refine ⟨.inl e,fun f ok => ?_⟩
    rw [e]
    exact ok.2
  have only (y) (my : y ∈ A) (ay : E a y) : y = b :=
    Classical.byContradiction fun e => second ⟨y,my,ay,Ne.symm e⟩
  have reduce : ∀ x ∈ A, ∀ y ∈ A, E x y → (x = a ∨ x = b ∨ y = a ∨ y = b) →
      (x = a ∧ y = b) ∨ y = a := by
    intro x mx y my xy touch
    rcases touch with rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,only _ my xy⟩
    · exact (leaf mx my ab xy).elim
    · exact .inr rfl
    exact .inl ⟨single _ _ _ xy ab,rfl⟩
  by_cases parent : ∃ t ∈ A, E t a
  · obtain ⟨t,_,ta⟩ := parent
    have ne : t ≠ a := fun e => (inc _ _ ta).ne (congrArg rank e)
    have tb : t ≠ b := fun e => ((inc _ _ ta).trans (inc _ _ ab)).ne (congrArg rank e)
    refine ⟨a,ma,b,mb,diff,a,_,chain s ne tb diff,?_⟩
    intro x mx y my xy touch
    rcases reduce _ mx _ my xy touch with ⟨rfl,rfl⟩|rfl
    · exact ⟨.inl rfl,fun _ h => h.2⟩
    refine ⟨.inr rfl,fun f h => ?_⟩
    rw [single _ _ _ xy ta]
    exact h.1
  refine ⟨a,ma,b,mb,diff,a,_,pair s diff,?_⟩
  intro x mx y my xy touch
  rcases reduce _ mx _ my xy touch with ⟨rfl,rfl⟩|rfl
  · exact ⟨.inl rfl,fun _ h => h⟩
  exact (parent ⟨x,mx,xy⟩).elim

end OnlineReachabilityPreservers.Detour.Grove
