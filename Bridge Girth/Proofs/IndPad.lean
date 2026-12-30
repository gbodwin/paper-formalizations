import IndExtremal
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {L : List (Piece V)} {t r : Piece V}
variable {C : Costs V}
variable {B : ∀ d, Row C G o d} {F : V × V → Piece V}
variable {A : List (V × V)} {W : ∀ d, Row (prices s f) G o d}

def square (l : List V) := l.flatMap (fun x => l.map (fun y => (x,y)))

theorem gridND {l m : List V} (n : l.Nodup) (d : m.Nodup) :
    (l.flatMap (fun x => m.map (fun y => (x,y)))).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨mapDistinct d (fun _ _ _ _ e => (Prod.mk.inj e).2),ih hl,?_⟩
    rintro ⟨u,v⟩ mem c hc eq
    subst c
    simp at mem hc
    exact hx (mem.2 ▸ hc.1)

theorem squareSize (l : List V) : (square l).length=l.length*l.length := by
  unfold square
  generalize l=l' at *
  have h : ∀ m : List V, (m.flatMap (fun x => l'.map (fun y => (x,y)))).length =
      m.length*l'.length := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact h _

theorem squareMem : e∈square vs ↔ e.1∈vs ∧ e.2∈vs := by
  cases e; simp [square]

theorem pad {D : Arcs} (nd : D.Nodup) (i : Within D (List.range n))
    (b : D.length≤p) (fit : p≤n*n) :
    ∃ A, D ⊆ A ∧ A.Nodup ∧ Within A (List.range n) ∧ A.length=p := by
  let S := square (List.range n)
  have g : S.Nodup := gridND List.nodup_range List.nodup_range
  let F := select S (fun x => x∉D)
  let L := F.take (p-D.length)
  have h : S ⊆ D++F := by
    intro e v
    by_cases k : e∈D
    · exact List.mem_append_left _ k
    exact List.mem_append_right _ (sel.mpr ⟨v,k⟩)
  have a := g.length_le_of_subset h
  rw [show S.length=n*n by simp [S,squareSize],List.length_append] at a
  have u : L.Sublist F := List.take_sublist _ _
  refine ⟨D++L,List.subset_append_left _ _,List.nodup_append.mpr
    ⟨nd,u.nodup (sub.nodup g),?_⟩,?_,?_⟩
  · intro x j y k eq
    subst y
    exact (sel.mp (u.subset k)).2 j
  · intro e v
    rcases List.mem_append.mp v with j|j
    · exact i _ j
    exact squareMem.mp (sel.mp (u.subset j)).1
  simp only [L,List.length_append,List.length_take]
  omega

theorem atMost (dp : DP s (attained s) n p k) (fit : p≤n*n)
    {G D : Arcs} {f : Nat × Nat → R}
    (v : G.Nodup) (w : D.Nodup) (i : Within G (List.range n))
    (j : Within D (List.range n)) (b : D.length≤p) (pos : Positive (prices s f) G) :
    ∃ H, H.Sublist G ∧ Preserves (prices s f) G H D ∧ H.length≤k := by
  obtain ⟨A,e,d,m,r⟩ := pad w j b fit
  obtain ⟨H,g,h,q⟩ := dp.1 G A f v d i m r (pos.stable.defined A)
  exact ⟨H,g,fun _ a => h _ (e a),q⟩

theorem maximal (dp : DP s (attained s) n p k) (fit : p≤n*n)
    (w : Witness33 s n p j) : j≤k := by
  obtain ⟨H,A,_,v,d,i,g,b,rfl,pos,_,a⟩ := w
  obtain ⟨K,h,r,t⟩ := atMost dp fit v d i g b pos
  rw [a K h r] at t
  exact t

theorem sharp33 (u : DenseScale s) (d : Translations s)
    (dp : DP s (attained s) n p k) (fit : p≤n*n) :
    Witness33 s n p k ∧ ∀ j, Witness33 s n p j → j≤k :=
  ⟨lemma33 u d dp,fun _ w => maximal dp fit w⟩

end Bridge.Clean.Distance
