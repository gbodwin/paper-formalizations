import RestorableShortestPaths.CoreSearchExact

/-!
# Computing the offset and detecting a failure in a short suffix

Suffixes contain ordered arcs. Either presentation of an undirected failed
edge is accepted. The computed hop offset is the source distance of its
head in the lower-fault graph and agrees at every participating vertex.
-/

namespace RestorableShortestPaths.Distributed.Truncated

universe u
variable {V : Type u} {G : Graph V} {s t u v x y : V} {e : Arc V}
    {p q a b : Route V} {d d' L B : Nat}

def tail (L : Nat) (p : Route V) := p.drop (p.length - L)

theorem tail_length (L : Nat) (p : Route V) : (tail L p).length ≤ L := by
  rw [tail,List.length_drop]
  omega

theorem tail_append (L : Nat) (p : Route V) :
    p = p.take (p.length-L) ++ tail L p :=
  (List.take_append_drop _ _).symm

theorem window_iff : Window L p e ↔ ¬ Avoids (tail L p) e := by
  constructor
  · rintro ⟨a,b,c,rfl,hh,hl⟩
    have hle : (a ++ c::b).length - L ≤ a.length := by
      rw [List.length_append,List.length_cons]
      omega
    unfold tail
    rw [List.drop_append_of_le_length hle,avoids_append,avoids_cons]
    exact fun h => h.2.1 hh
  · intro h
    have hh : ∃ c ∈ tail L p, SameEdge e c := by
      rcases not_avoids.mp h with h | h
      · exact ⟨_,h,.inl rfl⟩
      · exact ⟨_,h,.inr rfl⟩
    obtain ⟨c,hc,he⟩ := hh
    obtain ⟨a,b,heq⟩ := List.mem_iff_append.mp hc
    have hlen := tail_length L p
    rw [heq,List.length_append,List.length_cons] at hlen
    refine ⟨p.take (p.length-L) ++ a,b,c,?_,he,by omega⟩
    rw [List.append_assoc,← heq]
    exact tail_append L p

def Depth (G : Graph V) (s : V) (e : Arc V) (d : Nat) : Prop :=
  ∃ x y a, SameEdge e (x,y) ∧ Shortest G s y (a ++ [(x,y)]) ∧ d = a.length+1

theorem Depth.unique (h : Depth G s e d) (h' : Depth G s e d') : d = d' := by
  obtain ⟨x,y,a,hxy,ha,rfl⟩ := h
  obtain ⟨u,v,b,huv,hb,rfl⟩ := h'
  rcases sameEdge_trans (sameEdge_symm hxy) huv with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have he := Nat.le_antisymm (ha.min _ hb.walk) (hb.min _ ha.walk)
    simpa using he
  · change (u,v) = (y,x) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have h₁ := (steps ha (List.mem_append_right _ List.mem_cons_self)).2
    have h₂ := (steps hb (List.mem_append_right _ List.mem_cons_self)).2
    exact (h₁.conflict h₂).elim

theorem depth_of_cut (hp : Shortest G s t (a ++ (x,y)::b)) (he : SameEdge e (x,y)) :
    Depth G s e (a.length+1) := by
  obtain ⟨z,hz,hb⟩ := hp.walk.split
  obtain ⟨rfl,hxy,hy⟩ := hb.uncons
  have h : Shortest G s t ((a ++ [(z,y)]) ++ b) := by simpa using hp
  exact ⟨z,y,a,he,h.left (hz.append (.single hxy)) hy,rfl⟩

theorem Window.depth (h : Window L p e) (hp : Shortest G s t p) :
    ∃ d, Depth G s e d ∧ d ≤ p.length ∧ p.length < d+L := by
  obtain ⟨a,b,⟨x,y⟩,rfl,he,hl⟩ := h
  exact ⟨_,depth_of_cut hp he,by rw [List.length_append,List.length_cons]; omega,
    by rw [List.length_append,List.length_cons]; omega⟩

/-- A surviving lower-fault route can also be used as a witness in the
original graph. A different shortest path visiting the same undirected
edge may use its opposite orientation, at a cost of one extra hop. -/
theorem Window.transfer (h : Window L q e) (hw : Walk G s t q)
    {r : Route V} (ht : Shortest G s t r) (hp : Walk G s u p)
    (hl : p.length ≤ r.length+B) (he : ¬ Avoids p e) : Window (L+B+1) p e := by
  obtain ⟨a,b,⟨x,y⟩,rfl,hxy,hb⟩ := h
  obtain ⟨z,_,hz⟩ := hw.split
  obtain ⟨rfl,hadj,hb'⟩ := hz.uncons
  have hh : ∃ d ∈ p, SameEdge e d := by
    rcases not_avoids.mp he with he | he
    · exact ⟨_,he,.inl rfl⟩
    · exact ⟨_,he,.inr rfl⟩
  obtain ⟨⟨v,w⟩,hm,hd⟩ := hh
  obtain ⟨c,f,rfl,hc,hw',_⟩ := hp.cutArc hm
  refine ⟨c,f,(v,w),rfl,hd,?_⟩
  rw [List.length_append,List.length_cons] at hl
  rcases sameEdge_trans (sameEdge_symm hxy) hd with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have := ht.min _ (hc.append (.cons hw' hb'))
    rw [List.length_append,List.length_cons] at this
    omega
  · change (v,w) = (y,z) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have := ht.min _ (hc.append hb')
    rw [List.length_append] at this
    omega

variable [DecidableEq V]

def locate (hops : Nat) (e : Arc V) : Route V → Option Nat
  | [] => none
  | a::p => if a = e ∨ a = e.swap then some (hops - p.length) else locate hops e p

theorem locate_some {hops : Nat} : (locate hops e p).isSome = true ↔ ¬ Avoids p e := by
  induction p with
  | nil => simp [locate]
  | cons a p ih =>
    rw [locate,avoids_cons]
    unfold SameEdge
    split <;> simp_all

theorem locate_cut {hops : Nat} (h : locate hops e p = some d) :
    ∃ a b c, p = a ++ c::b ∧ SameEdge e c ∧ d = hops - b.length := by
  induction p with
  | nil => contradiction
  | cons c p ih =>
    rw [locate] at h
    split at h
    · rename_i he
      exact ⟨[],p,c,rfl,he,(Option.some.inj h).symm⟩
    obtain ⟨a,b,f,rfl,hf,hd⟩ := ih h
    exact ⟨c::a,b,f,rfl,hf,hd⟩

theorem locate_depth (hp : Shortest G s t p)
    (h : locate p.length e (tail L p) = some d) : Depth G s e d := by
  obtain ⟨a,b,⟨x,y⟩,heq,he,hd⟩ := locate_cut h
  have hcut := tail_append L p
  rw [heq,← List.append_assoc] at hcut
  have hlen := congrArg List.length hcut
  rw [List.length_append,List.length_cons] at hlen
  rw [hcut] at hp
  rw [show d = (p.take (p.length-L) ++ a).length+1 by omega]
  exact depth_of_cut hp he

end RestorableShortestPaths.Distributed.Truncated
