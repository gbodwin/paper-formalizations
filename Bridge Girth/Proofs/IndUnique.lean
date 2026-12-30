import IndDecode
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

def Unique (C : Costs V) (G : List (V × V)) (d : V × V) (l : List (V × V)) :=
  Min C G d.1 d.2 l ∧ ∀ m, Min C G d.1 d.2 m → m=l

def Independent (C : Costs V) (H A : List (V × V)) :=
  (∀ d∈A, ∃ l, Unique C H d l) ∧
  ∀ d∈A, ∀ q∈A, d≠q → ∀ l m, Min C H d.1 d.2 l → Min C H q.1 q.2 m →
    ∀ e∈l, e∉m

def Hard (C : Costs V) (H A : List (V × V)) :=
  ∀ K, K.Sublist H → Preserves C H K A → K=H

def newPair (B : ∀ d, Row C G o d) (d : V × V) := ((B d).start,d.2)
def letters (B : ∀ d, Row C G o d) (d : V × V) := (B d).parts.map Piece.arc

theorem Code.unique (b : Code W H F) (pos : Positive (prices s f) G) (d : V × V) :
    Unique (prices s (bill s f F)) H (newPair W d) (letters W d) := by
  have h : ∀ t∈(W d).parts, Live W t := fun t i => ⟨d,i⟩
  obtain ⟨p,q⟩ := b.route (W d).chain h
  have fix : ∀ m, Path H (W d).start d.2 m →
      (prices s (bill s f F)).le m (letters W d) → m=letters W d := by
    intro m a le
    apply b.fixed pos (W d).chain h a
    change s.le (cost s f (expand F m)) _
    rw [← q,expandCost,expandCost]
    exact le
  refine ⟨⟨p,?_⟩,fun m a => fix m a.1 (a.2 _ p)⟩
  intro m a
  rcases (prices s (bill s f F)).total (letters W d) m with g|g
  · exact g
  rw [fix m a g]
  exact s.refl _

theorem disjoint (pos : Positive C G) (i : e∈letters B d) (j : e∈letters B q) :
    d=q := by
  obtain ⟨t,a,rfl⟩ := List.mem_map.mp i
  obtain ⟨u,g,h⟩ := List.mem_map.mp j
  have eq := Live.arcInj (B:=B) pos (t:=u) (r:=t) ⟨q,g⟩ ⟨d,a⟩ h
  subst u
  have p := ((B d).keys _).mp ⟨_,a,rfl⟩
  have r := ((B q).keys _).mp ⟨_,g,rfl⟩
  exact p.2.symm.trans r.2

noncomputable def active (B : ∀ d, Row C G o d) (D : List (V × V)) :=
  select D (fun d => letters B d≠[])

theorem Code.demands (b : Code W H F) (pos : Positive (prices s f) G) (g : D.Nodup)
    (v : Within H vs) : ((active W D).map (newPair W)).Nodup ∧
    Within ((active W D).map (newPair W)) vs := by
  constructor
  · refine mapDistinct (sub.nodup g) ?_
    intro d i q _ eq
    have j := (b.unique pos d).2
    rw [eq] at j
    have e := j _ (b.unique pos q).1
    obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ (sel.mp i).2
    exact disjoint (B:=W) (q:=q) pos m (e.symm ▸ m)
  intro e i
  obtain ⟨d,a,rfl⟩ := List.mem_map.mp i
  have h := (b.unique pos d).1.1
  rcases h.ends v with eq|k
  · have p := (b.unique pos d).1.2
    rw [eq] at h p
    exact False.elim ((sel.mp a).2 (h.zeroOnly (b.positive pos s f rfl) (p _ (.nil _))))
  exact k

end Bridge.Clean.Distance
