import RouteValue
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}
open Network Node Dye
variable {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P}
    {key : X → P × List (Link P V W)} {l z : List X} {rs : List P} {K : Nat}

variable {n T N t price : Nat}

theorem distinct (xs : List X) : ∃ l : List X, l.Nodup ∧ l.length≤xs.length ∧ xs ⊆ l := by
  induction xs with
  | nil => exact ⟨[],by simp,Nat.le_refl _,List.Subset.refl _⟩
  | cons x xs ih =>
    obtain ⟨l,p,h,s⟩ := ih
    by_cases m : x∈l
    · exact ⟨l,p,by simp;omega,fun _ g => (List.mem_cons.mp g).elim (fun e => e.symm ▸ m) (@s _)⟩
    refine ⟨x::l,List.nodup_cons.mpr ⟨m,p⟩,by simp [h],?_⟩
    intro i j
    rcases List.mem_cons.mp j with rfl|a
    · exact .head _
    exact .tail _ (s a)

def Exact (G : X → X → Prop) (D : X → Prop) (n : Nat) :=
  ∃ L : List (X ⊕ Nat), L.Nodup ∧ L.length=n ∧
    (∀ a b, G a b → Sum.inl a∈L ∧ Sum.inl b∈L) ∧ ∀ a, D a → Sum.inl a∈L

theorem isolates {G : X → X → Prop} {D : X → Prop}
    (h : xs.length≤n) (edges : ∀ a b, G a b → a∈xs ∧ b∈xs) (ds : ∀ a, D a → a∈xs) :
    Exact G D n := by
  obtain ⟨l,p,k,s⟩ := distinct xs
  let L := l.map (Sum.inl (β:=Nat)) ++ (List.range (n-l.length)).map Sum.inr
  have inside : ∀ x∈xs, Sum.inl x∈L := fun _ m =>
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,s m,rfl⟩))
  refine ⟨L,List.nodup_append.mpr ⟨mapDistinct p (fun _ _ _ _ e => Sum.inl.inj e),
    mapDistinct List.nodup_range (fun _ _ _ _ e => Sum.inr.inj e),?_⟩,by simp [L];omega,
    fun _ _ e => ⟨inside _ (edges _ _ e).1,inside _ (edges _ _ e).2⟩,fun _ h => inside _ (ds _ h)⟩
  intro a i b j eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp j
  cases eq

def Term (ds : List P) (v : Node P V W) := ∃ r∈ds, v=src r ∨ v=dst r

theorem support (g : Network.Gap G ds T N t price) : Exact G (Term ds) T := by
  obtain ⟨_,_,sz,_,e,m⟩ := g.finite
  apply isolates sz (fun a b i => ⟨(e a b i).1,(e a b i).2.1⟩)
  rintro _ ⟨r,h,rfl|rfl⟩
  · exact (m _ h).1
  exact (m _ h).2
end Bridge.Clean.LP
