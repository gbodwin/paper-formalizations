import RestorableShortestPaths.CoreFrameData

/-!
# Reading records only on local ports

The receiver at x sees a copy of its own transmission and incoming
streams from neighbors in its port list. Every inaccessible location is
replaced by an empty stream. These local views suffice for offsets,
neighbor seeds and publication decisions.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Blocks

variable {n bits H L B σ : Nat} {x y s : Fin n} {net : Inputs n}
    {raw lower : Mail n} {J : Key (Fin n)} {D : Data n} {R : Fin n → Data n}

def listen (net : Inputs n) (raw : Mail n) (x : Fin n) : Mail n :=
  fun y => if y = x ∨ y ∈ (net x).map Prod.fst then raw y else []

def View (net : Inputs n) (R : Fin n → Data n) (D : Data n) : Prop :=
  ∀ x y, y = x ∨ y ∈ (net x).map Prod.fst → R x y = D y

def baseView (net : Inputs n) (bits σ H : Nat) (raw : Mail n) (s : Fin n) :=
  fun x => baseFrom bits σ H (listen net raw x) s

def lowerView (net : Inputs n) (bits σ H B : Nat) (raw lower : Mail n) (s : Fin n) :=
  fun x => lowerFrom bits σ H B (listen net raw x) (listen net lower x) s

theorem view_base : View net (baseView net bits σ H raw s) (baseFrom bits σ H raw s) := by
  intro x y hy
  funext K
  simp only [baseView,baseFrom,listen,ite_eq_left hy]

theorem view_lower :
    View net (lowerView net bits σ H B raw lower s) (lowerFrom bits σ H B raw lower s) := by
  intro x y hy
  funext K
  simp only [lowerView,lowerFrom,baseFrom,listen,ite_eq_left hy]
  split <;> rfl

theorem View.self (h : View net R D) (x : Fin n) : R x x = D x := h x x (Or.inl rfl)

theorem View.near (h : View net R D) (x : Fin n) (J : Key (Fin n)) (L : Nat) :
    allNear J (R x) x L = allNear J D x L := by
  simp only [allNear,query,h.self x]

theorem View.offset (h : View net R D) (x : Fin n) (J : Key (Fin n)) (L B : Nat) :
    Truncated.offset J (R x) L B x = Truncated.offset J D L B x := by
  rw [Truncated.offset,Truncated.offset,h.near,query,query,h.self]

theorem View.seeds (h : View net R D) (x : Fin n) (J : Key (Fin n)) :
    Truncated.seeds J (R x) (survive J.full net x) =
      Truncated.seeds J D (survive J.full net x) := by
  unfold Truncated.seeds
  apply List.flatMap_congr
  intro p hp
  have hv := h x p.1 (Or.inr (List.mem_map.mpr ⟨_,(List.mem_filter.mp hp).1,rfl⟩))
  apply List.filterMap_congr
  intro cut _
  rw [ask,ask,hv]

def localSearch (J : Key (Fin n)) (R : Fin n → Data n) (net : Inputs n)
    (s : Fin n) (bits L B : Nat) : Search n bits :=
  ⟨s,survive J.full net,fun x => offset J (R x) L B x,fun x => seed J (R x) net L B x⟩

theorem View.search (h : View net R D) (J : Key (Fin n)) (s : Fin n) (bits L B : Nat) :
    localSearch J R net s bits L B = Truncated.search J D net s bits L B := by
  have ho : (fun x => Truncated.offset J (R x) L B x) = Truncated.offset J D L B :=
    funext (fun x => h.offset x _ _ _)
  have hs : (fun x => seed J (R x) net L B x) = seed J D net L B := by
    funext x
    simp only [seed,h.offset,h.seeds]
  rw [localSearch,ho,hs]
  rfl

theorem View.post (h : View net R D) (J : Key (Fin n)) (base ans : Cell n)
    (L B : Nat) (x : Fin n) :
    publish J (R x) base ans L B x = publish J D base ans L B x := by
  simp only [publish,h.near]

end RestorableShortestPaths.Distributed.Truncated.Blocks
