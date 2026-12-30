import MatchingChunks
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}

open Offline Three
variable {b : Nat} {r : X → Nat}

def record (f g r : X → Nat) (i : X) : Row := ⟨r i,f i,g i⟩

theorem ledger (d : Graph n t f g h) (nd : l.Nodup) (incl : l⊆t)
    (same : ∀ i∈l, ∀ j∈l, r i=r j → h i=h j) :
    (l.map (record f g r)).Nodup ∧ Induced (·∈l.map (record f g r)) := by
  have tr := fan d
  refine ⟨mapDistinct nd ?_,⟨?_,?_,?_,?_⟩⟩
  · intro i a j z eq
    exact tr.ab _ (incl a) _ (incl z) (congrArg Row.a eq) (congrArg Row.b eq)
  · intro e q u v eq a
    obtain ⟨i,x,rfl⟩ := List.mem_map.mp u
    obtain ⟨j,y,rfl⟩ := List.mem_map.mp v
    exact congrArg _ (tr.ac _ (incl x) _ (incl y) a (same _ x _ y eq))
  · intro e q u v eq a
    obtain ⟨i,x,rfl⟩ := List.mem_map.mp u
    obtain ⟨j,y,rfl⟩ := List.mem_map.mp v
    exact congrArg _ (tr.bc _ (incl x) _ (incl y) a (same _ x _ y eq))
  · intro e q u v a z
    obtain ⟨i,x,rfl⟩ := List.mem_map.mp u
    obtain ⟨j,y,rfl⟩ := List.mem_map.mp v
    exact congrArg _ (tr.ab _ (incl x) _ (incl y) a z)
  intro e q w u v o eq a z
  obtain ⟨i,x,rfl⟩ := List.mem_map.mp u
  obtain ⟨j,y,rfl⟩ := List.mem_map.mp v
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp o
  have edge := d.induced j (incl y) i (incl x) k (incl m) (same _ y _ x eq.symm)
    (.inl a) (.inr z)
  exact congrArg _ (edge.2.trans edge.1.symm)

structure Uniform (s : List Row) (N b : Nat) : Prop where
  nd : s.Nodup
  induced : Induced (·∈s)
  bounded : ∀ e∈s, e.a<N ∧ e.b<N ∧ e.c<N
  regular : ∀ c∈List.range N, mass s Row.c c=b

theorem assemble (pn : 0<n) (d : Graph n t f g h) (many : 2*n≤t.length) :
    ∃ s b, Uniform s n b ∧ 0<b ∧ t.length≤4*(n*b) := by
  let b := t.length/(2*n)
  have pos : 0<b := (Nat.le_div_iff_mul_le (by omega : 0<2*n)).mpr (by simpa using many)
  have len : n*b+n*b≤t.length := by
    have z := Nat.div_mul_le_self t.length (2*n)
    rw [Nat.mul_comm, Nat.mul_assoc,Nat.two_mul] at z
    exact z
  obtain ⟨l,r,nd,z,small,same,size⟩ := chunks pos pn d.nd
    (fun _ i => (d.vertices _ i).2.2) len
  obtain ⟨s,q⟩ := ledger d nd z same
  refine ⟨_,b,⟨s,q,?_,?_⟩,pos,?_⟩
  · intro e i
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp i
    have a := d.vertices _ (z m)
    exact ⟨a.1,a.2.1,small _ m⟩
  · intro c m
    rw [massMap]
    exact size c (List.mem_range.mp m)
  have j := Nat.div_add_mod t.length (2*n)
  have w := Nat.mod_lt t.length (by omega : 0<2*n)
  change 2*n*b + _ = _ at j
  rw [Nat.mul_assoc] at j
  have z2 := Nat.mul_le_mul_left n pos
  rw [Nat.mul_one] at z2
  omega

theorem core (hn : 40≤n) (large : 1024000*(n/20)≤M n) :
    ∃ s b, Uniform s (n/20) b ∧ 0<b ∧ M n≤2048000*((n/20)*b) := by
  obtain ⟨_,_,_,_,_,g,_,len⟩ := shrink hn
  obtain ⟨s,b,u,y,j⟩ := assemble (by omega) g (by omega)
  exact ⟨s,b,u,y,by omega⟩
end Bridge.Clean.Matching
