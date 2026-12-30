import PackWaste
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

noncomputable def vol (s : Rows P V) (S : V → Prop) := count s (fun z => S z.2)

def Direction (E F : Edge P V) := (∀ r x y, E r x y → F r x y) ∨
  (∀ r x y, E r x y → F r y x)

theorem expand {F : Edge P V} {S : V → Prop} {U : (P → Nat) → V → Prop}
    (D : Data E s ps vs) (dir : Direction E F) (ph : 0<h) (pd : 0<d)
    (hard : Tough E s ((8*h+4)*L+d) h)
    (I : V → List P) (len : ∀ x, S x → (I x).length ≤ L)
    (pos : 0<vol s S) (sm : 2*vol s S ≤ s.length)
    (mono' : ∀ f x, S x → U f x)
    (more : ∀ f r x y, S x → F r x y → r ∉ I x → f r=0 → U f y) :
    Frontier ps d h (vol s S) (fun f => vol s (U f)) := by
  let a := select s (fun z => S z.2)
  let b := select s (fun z => ¬S z.2)
  let t := select a (fun z => z.1 ∉ I z.2)
  have cap : a.length+b.length=s.length := part _ _
  change 0<a.length at pos
  change 2*a.length ≤ _ at sm
  have ta : t.Sublist a := sub
  have as' : a.Sublist s := sub
  have bs : b.Sublist s := sub
  have use : ∀ z ∈ a, S z.2 := fun _ m => (sel.mp m).2
  have dense : ∀ z ∈ a, (8*h+4)*L ≤ mass a Prod.snd z.2 := by
    intro z m
    apply Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (hard.1 z (as'.subset m)))
    apply (sub.nodup D.nd).length_le_of_subset
    intro y my
    obtain ⟨i,p⟩ := sel.mp my
    exact sel.mpr ⟨sel.mpr ⟨i,p.symm ▸ use z m⟩,p⟩
  have w := waste (as'.nodup D.nd) I (fun _ m => len _ (use _ m)) dense
  have l : count a (fun z => z.1 ∈ I z.2)+t.length=a.length := part _ _
  obtain ⟨u,v,j,c⟩ := maximalMatch F t b
  have eq : u.length=v.length := by simpa using congrArg List.length j.sameRows
  have i := diffSize ((ta.trans as').nodup D.nd) j.ln j.left
  have k := diffSize (bs.nodup D.nd) j.rn j.right
  rw [eq] at i
  have cost : a.length ≤ 8*h*v.length := by
    apply expensive (u:=(Reverse.minus t u).length) (v:=(Reverse.minus b v).length)
      ph w (by omega) k
    intro z
    apply hard.2.2
    refine ⟨Reverse.minus t u,Reverse.minus b v,S,sub.trans (ta.trans as'),sub.trans bs,
      fun _ m => use _ (ta.subset (sel.mp m).1), fun _ m => (sel.mp (sel.mp m).1).2,
      ?_,by omega,by omega,by rwa [← cap],by omega⟩
    exact dir.imp (fun p r x y m n e => c m n (p r x y e))
      (fun p r x y m n e => c n m (p r x y e))
  let g := fun f x => mass s Prod.snd x * flag (U f x ∧ ¬S x)
  refine ⟨⟨V,vs,v,_,g,j.rn,D.vertices,fun _ m => D.col _ (bs.subset (j.right m)),
    ticket D (fun z m => Nat.le_trans (Nat.le_add_left _ _) (hard.1 z m))
      pd j (ta.trans as').subset bs.subset S (fun _ m => use _ (ta.subset m)),?_,cost,?_⟩⟩
  · intro f z m e
    obtain ⟨x,mx,edge⟩ := j.witnesses z m
    have s' := more f _ _ _ (use _ (sel.mp mx).1) edge (sel.mp mx).2 e
    have y := (sel.mp (j.right m)).2
    simp [g,flag,s',y]
  intro f
  unfold vol g
  rw [filterSum vs D.vertices D.col,filterSum vs D.vertices D.col]
  apply Nat.le_sub_of_add_le
  rw [← add]
  apply mon
  intro x _
  by_cases e : S x
  · simp [flag,e,mono' f x e]
  have eq : (U f x ∧ ¬S x) = U f x := by simp [e]
  rw [eq]; simp [flag,e]

end Bridge.Clean.Hop.Packing
