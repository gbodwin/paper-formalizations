import Shadow
set_option autoImplicit false
namespace Bridge.Clean.Fan

/-- Three disjoint parts, each a copy of a duplicate-free list ps. -/
structure Graph (P : Type) where
  ab : P → P → Prop
  ac : P → P → Prop
  bc : P → P → Prop

variable {P X : Type} {ps : List P} {t : List X} {f g h : X → P}
def Graph.tri (G : Graph P) (a b c : P) := G.ac a c ∧ G.bc b c ∧ G.ab a b

noncomputable def Graph.copies (G : Graph P) (ps : List P) :=
  Dye.total ps (fun c => count (square ps) (fun u => G.tri u.1 u.2 c))

abbrev Mark (P : Type) := Nat × P × P
def hits (a b c : P) (m : Mark P) :=
  m = (0,a,b) ∨ m = (1,a,c) ∨ m = (2,b,c)

def Graph.erase (G : Graph P) (ps : List P) (B : Nat) :=
  ∃ l : List (Mark P), l.length ≤ B ∧
    ∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, G.tri a b c → ∃ m ∈ l, hits a b c m

def graph (t : List X) (f g h : X → P) : Graph P :=
  ⟨side t f g,side t f h,side t g h⟩

theorem Triangles.cost {B : Nat} (tr : Triangles ps t f g h)
    (cut : (graph t f g h).erase ps B) : t.length ≤ B := by
  classical
  obtain ⟨l,le,cover⟩ := cut
  have choose : ∀ i ∈ t, ∃ m ∈ l, hits (f i) (g i) (h i) m := by
    intro i m
    obtain ⟨a,b,c⟩ := tr.mem i m
    exact cover _ a _ b _ c ⟨⟨i,m,rfl,rfl⟩,⟨i,m,rfl,rfl⟩,⟨i,m,rfl,rfl⟩⟩
  obtain ⟨F,ok⟩ : ∃ F : X → Mark P, ∀ i ∈ t, F i ∈ l ∧ hits (f i) (g i) (h i) (F i) := by
    refine ⟨fun i => if m : i ∈ t then Classical.choose (choose i m) else (0,f i,g i),?_⟩
    intro i m
    simp only [dite_eq_left m]
    exact Classical.choose_spec (choose i m)
  apply Nat.le_trans _ le
  apply cardMap (f := F) tr.nd l (fun _ m => (ok _ m).1)
  intro i x j y eq
  have a := (ok i x).2
  have b := (ok j y).2
  rw [eq] at a
  rcases a with e|e|e <;> rw [e] at b <;> simp [hits] at b
  · exact tr.ab _ x _ y b.1 b.2
  · exact tr.ac _ x _ y b.1 b.2
  exact tr.bc _ x _ y b.1 b.2

def radius (p : Nat) := 4*(p.sqrt+1)
def lim (p : Nat) := p*(p + 2*(radius p*p))

theorem rad (p : Nat) : 4 ≤ radius p ∧ 16*p ≤ radius p*radius p := by
  unfold radius
  rw [Nat.mul_mul_mul_comm 4 (p.sqrt+1)]
  exact ⟨by omega,Nat.mul_le_mul_left 16 (Nat.le_of_lt (Nat.lt_succ_sqrt p))⟩

theorem copiesBound {V : Type} {s : Rows P V} {E : Edge P V} {w : X → V}
    (D : Board s t w f g h) (d : Plane E s) (tr : Triangles ps t f g h) :
    (graph t f g h).copies ps ≤ lim ps.length := by
  have a := Dye.mon (s := ps) (f := fun c => (link t f g h ps c).length)
    (g := fun _ => ps.length + 2*(radius ps.length*ps.length))
    (fun c _ => linkBound D d tr (rad _).1 (rad _).2 c)
  rw [Dye.const] at a
  exact a

def uniform (p B : Nat) :=
  ∀ (P : Type) (ps : List P) (G : Graph P), ps.Nodup → ps.length = p →
    G.copies ps ≤ lim p → G.erase ps B

theorem allEdges (p : Nat) : uniform p (p*p) := by
  intro P ps G _ l _
  refine ⟨(square ps).map (fun z => (0,z.1,z.2)),?_,?_⟩
  · rw [List.length_map,sqLength,l]; exact Nat.le_refl _
  intro a ha b hb _ _ _
  exact ⟨(0,a,b),List.mem_map.mpr ⟨(a,b),inSquare.mpr ⟨ha,hb⟩,rfl⟩,.inl rfl⟩

theorem least (p : Nat) : ∃ B, uniform p B ∧ ∀ j, uniform p j → B ≤ j := by
  obtain ⟨m,u,l,maxi⟩ := boundedMax (fun a => uniform p (p*p-a)) (p*p)
    ⟨0,allEdges p,Nat.zero_le _⟩
  refine ⟨_,u,?_⟩
  intro j g
  by_cases h : j ≤ p*p
  · have := maxi (p*p-j) (by rw [Nat.sub_sub_self h]; exact g) (by omega)
    omega
  omega

/-- A pure graph parameter. No path-system hypothesis occurs in its definition. -/
noncomputable def removal (p : Nat) := Classical.choose (least p)

theorem removal_spec (p : Nat) :
    uniform p (removal p) ∧ ∀ j, uniform p j → removal p ≤ j :=
  Classical.choose_spec (least p)
end Bridge.Clean.Fan
