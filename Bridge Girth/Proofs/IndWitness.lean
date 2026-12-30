import IndUnique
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

theorem Code.independent (b : Code W H F) (pos : Positive (prices s f) G)
    (D : List (V × V)) :
    Independent (prices s (bill s f F)) H ((active W D).map (newPair W)) := by
  constructor
  · intro d i
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp i
    exact ⟨_,b.unique pos q⟩
  intro d i q j ne l m a h e g z
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp i
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp j
  rw [(b.unique pos d).2 _ a] at g
  rw [(b.unique pos q).2 _ h] at z
  exact ne (congrArg _ (disjoint pos g z))

theorem Code.hard (b : Code W H F) (pos : Positive (prices s f) G)
    (a : Assigned (prices s f) G D o) (nd : H.Nodup) :
    Hard (prices s (bill s f F)) H ((active W D).map (newPair W)) := by
  intro K r h
  apply r.eq_of_length_le
  apply nd.length_le_of_subset
  intro e i
  obtain ⟨⟨d,v⟩,g⟩ := b.decode e i
  obtain ⟨j,t⟩ := ((W d).keys _).mp ⟨_,v,rfl⟩
  have k := (a _ j).1
  rw [t] at k
  have m : e∈letters W d := List.mem_map.mpr ⟨_,v,g⟩
  have f' : d∈active W D := sel.mpr ⟨k,fun eq => by rw [eq] at m;contradiction⟩
  have p := b.unique pos d
  obtain ⟨l,u,le⟩ := h _ (List.mem_map.mpr ⟨d,f',rfl⟩) _ p.1.1
  have w := p.2 l (p.1.weaken (u.change (fun _ z => r.subset (u.subset z))) le)
  exact u.subset (w.symm ▸ m)

def Witness33 (s : Scale R) (n p k : Nat) :=
  ∃ (H A : Arcs) (g : Nat × Nat → R), H.Nodup ∧ A.Nodup ∧
    Within H (List.range n) ∧ Within A (List.range n) ∧
    A.length≤p ∧ H.length=k ∧ Positive (prices s g) H ∧
    Independent (prices s g) H A ∧ Hard (prices s g) H A

theorem compress {G D : Arcs} {f : Nat × Nat → R} {o : Nat × Nat → Nat × Nat}
    (pos : Positive (prices s f) G) (a : Assigned (prices s f) G D o)
    (nd : G.Nodup) (g : D.Nodup) (v : Within G (List.range n)) :
    Witness33 s n D.length G.length := by
  let W := fun d => Classical.choice (rows pos a d)
  obtain ⟨H,F,b,h,i,j⟩ := encodeAll W pos nd v
  obtain ⟨m,k⟩ := b.demands pos g i
  refine ⟨H,_,bill s f F,h,m,i,k,?_,j,b.positive pos s f rfl,b.independent pos D,b.hard pos a h⟩
  rw [List.length_map];exact sub.length_le

end Bridge.Clean.Distance
