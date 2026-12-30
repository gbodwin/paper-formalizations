import PackExpand
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

open Time.Nest.Scale
variable {r : P} {x y : V} {F : Edge P V}

def Path (E : Edge P V) (r : P) (x : V) (L : Nat) (a : Palette P) (y : V) (l : List P) :=
  Run E l x y ∧ l.Nodup ∧ l.length ≤ L ∧ ∀ q ∈ l, q≠r ∧ a q

def reached (E : Edge P V) (r : P) (x : V) (L : Nat) (a : Palette P) (y : V) :=
  ∃ l, Path E r x L a y l

noncomputable def ball (s : Rows P V) (E : Edge P V) (r : P) (x : V) (L i : Nat)
    (a : Palette P) := vol s (reached E r x (L-i) a)

theorem wider {i : Nat} {a : Palette P} {f : P → Nat}
    (g : reached F r x (L-(i+1)) a y) :
    reached F r x (L-i) (enlarge ps a f) y := by
  obtain ⟨l,u,n,b,o⟩ := g
  exact ⟨l,u,n,by omega,fun q m => ⟨(o q m).1,.inl (o q m).2⟩⟩

theorem arm (D : Data E s ps vs) (dir : Direction E F)
    (inside : ∀ ⦃q x y⦄, F q x y → q ∈ ps)
    (ph : 0<h) (pd : 0<d) (cap : s.length ≤ 2^h)
    (hard : Tough E s ((8*h+4)*(L+1)+d) h) (m : inc s r x) :
    Arm ps d h s.length L (ball s F r x L) := by
  classical
  refine ⟨cap,?_,?_,?_⟩
  · intro i a
    have e : reached F r x (L-i) a x := ⟨[],.nil,by simp,by simp,by simp⟩
    exact List.length_pos_of_mem (sel.mpr ⟨m,e⟩)
  · intro i a f
    exact weaker (fun _ _ g => wider g)
  intro i hi a sm
  let S := reached F r x (L-(i+1)) a
  let I := fun y => if u : S y then r :: Classical.choose u else []
  have spec : ∀ y, S y → ∃ l, I y=r::l ∧ Path F r x (L-(i+1)) a y l := by
    intro y h
    exact ⟨_,by simp [I,h],Classical.choose_spec h⟩
  apply expand (S:=S) (U:=fun f => reached F r x (L-i) (enlarge ps a f))
    D dir ph pd hard I _ _ sm (fun _ _ => wider)
  · intro f q y z my e fresh live'
    obtain ⟨l,eq,u,n,b,c⟩ := spec y my
    rw [eq,List.mem_cons,not_or] at fresh
    refine ⟨l++[q],concatRun u (.step e .nil),?_,by simp; omega,?_⟩
    · exact List.nodup_append.mpr ⟨n,by simp,fun p mp t mt eq' => fresh.2 (by
        rw [List.mem_singleton.mp mt] at eq'; exact eq' ▸ mp)⟩
    intro p mp
    rcases List.mem_append.mp mp with mp|mp
    · exact ⟨(c p mp).1,.inl (c p mp).2⟩
    rw [List.mem_singleton.mp mp]
    exact ⟨fresh.1,.inr ⟨inside e,live'⟩⟩
  · intro y my
    obtain ⟨l,eq,_,_,b,_⟩ := spec y my
    rw [eq,List.length_cons]; omega
  have e : S x := ⟨[],.nil,by simp,by simp,by simp⟩
  exact List.length_pos_of_mem (sel.mpr ⟨m,e⟩)

end Bridge.Clean.Hop.Packing
