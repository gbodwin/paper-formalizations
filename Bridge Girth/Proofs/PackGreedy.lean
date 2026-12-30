import PackReach
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

structure Match (E : Edge P V) (s t u v : Rows P V) : Prop where
  left : u ⊆ s
  right : v ⊆ t
  ln : u.Nodup
  rn : v.Nodup
  sameRows : u.map Prod.fst = v.map Prod.fst
  witnesses : ∀ z ∈ v, ∃ x, inc s z.1 x ∧ E z.1 x z.2

theorem maximalMatch (E : Edge P V) (s t : Rows P V) :
    ∃ u v, Match E s t u v ∧ Across E (Reverse.minus s u) (Reverse.minus t v) := by
  let good := fun m => ∃ u v, Match E s t u v ∧ u.length=m
  obtain ⟨_,⟨u,v,k,rfl⟩,_,b⟩ := boundedMax good s.length
    ⟨0,⟨[],[],⟨by simp,by simp,by simp,by simp,rfl,by simp⟩,rfl⟩,by omega⟩
  refine ⟨u,v,k,?_⟩
  intro r x y mx my e
  obtain ⟨a,p⟩ := sel.mp mx
  obtain ⟨c,q⟩ := sel.mp my
  have w : Match E s t ((r,x)::u) ((r,y)::v) := by
    refine ⟨List.cons_subset.mpr ⟨a,k.left⟩,List.cons_subset.mpr ⟨c,k.right⟩,
      List.nodup_cons.mpr ⟨p,k.ln⟩,List.nodup_cons.mpr ⟨q,k.rn⟩,
      by simp [k.sameRows],?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨x,a,e⟩
    exact k.witnesses z m
  have := b _ ⟨_,_,w,rfl⟩ (w.ln.length_le_of_subset w.left)
  simp at this; omega

theorem diffSize (nd : s.Nodup) (tn : t.Nodup) (inside : t ⊆ s) :
    (Reverse.minus s t).length + t.length = s.length := by
  have e : count s (fun z => z ∈ t) = t.length := by
    apply Nat.le_antisymm
    · exact (sub.nodup nd).length_le_of_subset (fun _ m => (sel.mp m).2)
    exact tn.length_le_of_subset (fun _ m => sel.mpr ⟨inside m,m⟩)
  rw [Nat.add_comm,← e]; exact part _ _

theorem filterSum {S : V → Prop} (vs : List V) (nv : vs.Nodup)
    (inside : ∀ z ∈ s, z.2 ∈ vs) :
    count s (fun z => S z.2) = total vs (fun x => mass s Prod.snd x * flag (S x)) := by
  rw [← Time.Trace.flatten s Prod.snd vs nv inside (fun x => flag (S x)),flags]

end Bridge.Clean.Hop.Packing
