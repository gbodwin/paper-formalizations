import FlowModel
set_option autoImplicit false
namespace Bridge.Clean.Flow
open scoped Classical
open Offline Offline.Three Offline.Forest Offline.Forest.Vertex Matching
variable {V : Type} {G Y : V → V → Prop} {d : V × V} {b n p k N T K : Nat}
    {s : List Row} {D : Pad} {v : List (V × V)}

def cap6 (b : Nat) : Node6 → Node6 → Nat
  | .inl _,.inl _ => 1
  | _,_ => b

def job (e : Row) : Net Node6
  | .inl x,.inl y => Uses e x y
  | _,_ => False

def pay6 (N : Nat) : List (Node6 × Node6) :=
  (Matching.slots N).map (fun e => (.inl e.1,.inl e.2))
def board (n N : Nat) : List Node6 :=
  (nodes N).map Sum.inl ++ (List.range (2*(n/4))).map Sum.inr

theorem route {e : Row} (i : e∈s) :
    Travel (fun x y => extendGraph (EdgeOf s) D x y ∧ job e x y)
      (.inl (src e.c)) (.inl (dst e.c)) 5 :=
  .step ⟨.old ⟨e,i,.enter⟩,Uses.enter⟩ (.step ⟨.old ⟨e,i,.left⟩,Uses.left⟩
    (.step ⟨.old ⟨e,i,.middle⟩,Uses.middle⟩ (.step ⟨.old ⟨e,i,.right⟩,Uses.right⟩
      (.step ⟨.old ⟨e,i,.exit⟩,Uses.exit⟩ (.nil _)))))

theorem send (a : Certificate n p T K N b s D) (d : Node6 × Node6)
    (i : d∈demands N D) : Send (extendGraph (EdgeOf s) D) (cap6 b) b d := by
  rcases List.mem_append.mp i with j|j
  · obtain ⟨c,h,rfl⟩ := List.mem_map.mp j
    let f := fun e : Row => e.c=c
    refine ⟨(select s f).map job,?_,?_,?_⟩
    · rw [List.length_map];exact (a.fractional _ h).1
    · intro g m
      obtain ⟨e,v,rfl⟩ := List.mem_map.mp m
      obtain ⟨z,he⟩ := sel.mp v
      change e.c=c at he
      rw [← he]
      exact ⟨5,route z⟩
    intro x y
    rw [massOfMap,nested]
    have emp : count s (fun _ => False)=0 := by simp [count,select]
    cases x <;> cases y <;> simp only [job,cap6,and_false,emp,Nat.zero_le]
    exact (a.fractional _ h).2 _ _
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp j
  exact direct (.new h) (Nat.le_refl b)

theorem spend (Y : Net Node6) (N : Nat) :
    let u := select (List.range N) (fun i => Y (.inl (li i)) (.inl (lo i)))
    let v := select (List.range N) (fun i => Y (.inl (ri i)) (.inl (ro i)))
    cost (pay6 N) Y=u.length+v.length := by
  unfold cost pay6
  rw [massOfMap,Matching.slots]
  simp only [count,select,List.filter_append,List.length_append,List.filter_map,
    List.length_map,Function.comp_def]

theorem serveCore (a : Certificate n p T K N b s D) (Y : Net Node6)
    (z : Buys (extendGraph (EdgeOf s) D) Y (demands N D)) :
    let u := select (List.range N) (fun i => Y (.inl (li i)) (.inl (lo i)))
    let v := select (List.range N) (fun i => Y (.inl (ri i)) (.inl (ro i)))
    ∀ d∈demands N D, ∃ k, Travel (extendGraph (Forest.Sub s u v) D) d.1 d.2 k := by
  intro u v d i
  obtain ⟨k,w⟩ := z _ i
  refine ⟨k,use w ?_⟩
  rintro x y ⟨q,j⟩
  cases q with
  | new h => exact .new h
  | @old x y g =>
    refine .old ⟨g,?_,?_⟩
    · rintro i rfl rfl
      obtain ⟨e,m,o⟩ := g
      generalize eq : li i=l at o
      cases o
      exact sel.mpr ⟨List.mem_range.mpr (a.board.bounded e m).1,j⟩
    · rintro i rfl rfl
      obtain ⟨e,m,o⟩ := g
      generalize eq : ri i=l at o
      cases o
      exact sel.mpr ⟨List.mem_range.mpr (a.board.bounded e m).2.1,j⟩

theorem pricing (b N : Nat) : price (pay6 N) (cap6 b)=(Matching.slots N).length := by
  have h : ∀ l : List (Vertex × Vertex), price
      (l.map (fun e => (Sum.inl e.1,Sum.inl e.2))) (cap6 b)=l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [price,List.map_cons,Dye.plus,cap6,List.length_cons] at *
      omega
  exact h _
end Bridge.Clean.Flow
