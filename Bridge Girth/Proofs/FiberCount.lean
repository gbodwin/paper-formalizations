import Fibers
set_option autoImplicit false
namespace Bridge.Clean.Hop.Box
variable {m k : Nat}

def localize (a : Cell m) (z : Nat × Nat) : Line m × Point m :=
  (label a z.1,(a,z.2))
def dataRows (l : List (Cell m)) := l.flatMap fun a => Trade.rows.map (localize a)
def dataPoints (l : List (Cell m)) :=
  l.flatMap fun a => Trade.nodes.map (fun x => (a,x))

theorem value {r : Nat} (h : r ∈ Trade.labels) : (dir r).val = r := by
  simp [dir,show r<11 from List.mem_range.mp h]

theorem val' (i : Fin 11) : dir i.val = i := by simp [dir,i.isLt]

theorem labelValue (a : Cell m) {r : Nat} (h : r ∈ Trade.labels) :
    (label a r).1.val = r := value h

theorem listND {X Y Z : Type} {l : List X} {t : List Y} (f : X → Y → Z)
    (nl : l.Nodup) (nt : t.Nodup)
    (inj : ∀ a b x y, x ∈ t → y ∈ t → f a x = f b y → a=b ∧ x=y) :
    (l.flatMap (fun a => t.map (f a))).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nl
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨mapDistinct nt (fun x hx y hy eq => (inj a a x y hx hy eq).2),ih tail,?_⟩
    intro u hu v hv eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,hb,e⟩ := List.mem_flatMap.mp hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
    exact no ((inj a b _ _ hx hy eq).1.symm ▸ hb)

variable {l : List (Cell m)} {ps : List (Line m)}

theorem rowND (nd : l.Nodup) : (dataRows l).Nodup := by
  apply listND localize nd Trade.valid.nd
  rintro a b ⟨r,x⟩ ⟨q,y⟩ mr mq h
  obtain ⟨ab,xy⟩ := Prod.mk.inj (Prod.mk.inj h).2
  have e : (label a r).1.val = (label b q).1.val :=
    congrArg (fun t : Line m => t.1.val) (Prod.mk.inj h).1
  rw [labelValue a (Trade.valid.row _ mr),labelValue b (Trade.valid.row _ mq)] at e
  exact ⟨ab,Prod.ext e xy⟩

theorem present (all : ∀ a, a ∈ l) (q : Line m) (x : Point m) :
    inc (dataRows l) q x ↔ onLine q x := by
  constructor
  · intro h
    obtain ⟨a,_,p⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨r,y⟩,mem,eq⟩ := List.mem_map.mp p
    obtain ⟨hq,hx⟩ := Prod.mk.inj eq
    subst q; subst x
    exact ⟨rfl,by rw [labelValue a (Trade.valid.row (r,y) mem)]; exact mem⟩
  intro h
  have e : label x.1 q.1.val = q := by
    unfold label; rw [val']; exact Prod.ext rfl h.1.symm
  exact List.mem_flatMap.mpr ⟨_,all x.1,List.mem_map.mpr
    ⟨(q.1.val,x.2),h.2,Prod.ext e rfl⟩⟩

theorem board (nd : l.Nodup) (all : ∀ a, a ∈ l)
    (np : ps.Nodup) (full : ∀ a, a ∈ ps) :
    Data step (dataRows l) ps (dataPoints l) := by
  refine ⟨?_,rowND nd,np,?_,fun _ _ => full _,?_⟩
  · rw [show inc (dataRows l) = onLine from funext fun q =>
      funext fun x => propext (present all q x)]
    exact system _
  · exact listND (fun a y => (a,y)) nd Trade.valid.vertices
      (fun _ _ _ _ _ _ eq => Prod.mk.inj eq)
  rintro ⟨q,x⟩ h
  have mem := ((present all q x).mp h).2
  exact List.mem_flatMap.mpr ⟨_,all x.1,List.mem_map.mpr
    ⟨x.2,Trade.valid.col _ mem,rfl⟩⟩

theorem rowCount (l : List (Cell m)) : (dataRows l).length = l.length*48 := by
  simp [dataRows,List.length_flatMap,List.map_const',List.sum_replicate_nat,Trade.size]

theorem pointCount (l : List (Cell m)) : (dataPoints l).length = l.length*24 := by
  simp [dataPoints,List.length_flatMap,List.map_const',List.sum_replicate_nat,Trade.nodes]

end Bridge.Clean.Hop.Box
