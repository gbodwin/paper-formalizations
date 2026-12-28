import RestorableShortestPaths.CoreWindowJob

/-!
# Suffix records and executable local activation rule

The active window has width L+B+1. Two more arcs in a neighbor's record
suffice to test whether that neighbor has a valid lower-fault path for
the full job. A vertex can check the narrower publication window L from
the same data. Only available records are interpreted as valid answers.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H d f : Nat} {s t x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e : Arc (Fin n)}
  {J : Key (Fin n)} {c : Cut (Fin n)} {p : Route (Fin n)}

theorem tail_tail {V : Type} (p : Route V) (hl : L ≤ H) :
    tail L (tail H p) = tail L p := by
  rw [tail,tail,tail,List.length_drop,List.drop_drop]
  congr 1
  omega

structure Record (n : Nat) where
  val : Label n
  trail : Route (Fin n)
  deriving DecidableEq

def record (w : Arc (Fin n) → Int) (H : Nat) (p : Route (Fin n)) : Record n :=
  ⟨label w p,tail H p⟩

abbrev Data (n : Nat) := Fin n → Route (Fin n) → Option (Record n)

def Record.find (r : Record n) (H : Nat) (e : Arc (Fin n)) :=
  locate r.val.hops e (tail H r.trail)

theorem record_find (w : Arc (Fin n) → Int) (hl : L ≤ H) :
    ((record w H p).find L e).isSome = true ↔ Window L p e := by
  rw [Record.find,record,tail_tail _ hl,locate_some,window_iff]

theorem record_depth (hp : Shortest G s t p) (hl : L ≤ H)
    (hd : (record w H p).find L e = some d) : Depth G s e d := by
  rw [Record.find,record,tail_tail _ hl] at hd
  exact locate_depth hp hd

def width (L B : Nat) := L+B+1
def stored (L B : Nat) := width L B + 2

variable {D : Data n} {r : Record n}

structure Accurate (J : Key (Fin n)) (G : Graph (Fin n)) (ρ : Family (Fin n))
    (w : Arc (Fin n) → Int) (s : Fin n) (L B : Nat) (D : Data n) : Prop where
  sound : ∀ {c x r}, c ∈ J.cuts → D x c.lower = some r →
    Reach (G.without c.lower) s x ∧ r = record w (stored L B) (ρ c.lower s x)
  complete : ∀ {c x}, c ∈ J.cuts → J.Region G ρ s L B x →
    D x c.lower = some (record w (stored L B) (ρ c.lower s x))

def query (D : Data n) (x : Fin n) (H : Nat) (c : Cut (Fin n)) : Option Nat :=
  (D x c.lower).bind fun r => r.find H c.edge

def allNear (J : Key (Fin n)) (D : Data n) (x : Fin n) (H : Nat) : Bool :=
  J.cuts.all fun c => (query D x H c).isSome

def offset (J : Key (Fin n)) (D : Data n) (L B : Nat) (x : Fin n) : Option Nat :=
  if allNear J D x (width L B) then query D x (width L B) J.first else none

theorem Accurate.query_iff (h : Accurate J G ρ w s L B D)
    (hc : c ∈ J.cuts) (hl : H ≤ stored L B) :
    (query D x H c).isSome = true ↔
      (D x c.lower).isSome = true ∧ Window H (ρ c.lower s x) c.edge := by
  unfold query
  cases he : D x c.lower with
  | none => simp
  | some r =>
    obtain ⟨_,rfl⟩ := h.sound hc he
    simp [record_find _ hl]

theorem Accurate.near (h : Accurate J G ρ w s L B D) (hl : H ≤ stored L B)
    (hn : allNear J D x H = true) (hc : c ∈ J.cuts) :
    Window H (ρ c.lower s x) c.edge :=
  ((h.query_iff hc hl).mp (List.all_eq_true.mp hn c hc)).2

theorem offset_active
    (hx : offset J D L B x = some d) :
    allNear J D x (width L B) = true := by
  unfold offset at hx
  split at hx
  · assumption
  · contradiction

theorem Accurate.depth (h : Accurate J G ρ w s L B D) (hJ : J.Legal G f) (hr : RPTS G f ρ)
    (hx : offset J D L B x = some d) :
    Depth (G.without J.first.lower) s J.first.edge d := by
  rw [offset,ite_eq_left (offset_active hx),query] at hx
  obtain ⟨r,hv,hd⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨hj,rfl⟩ := h.sound J.first_mem hv
  obtain ⟨h₁,h₂,_⟩ := hJ.lower J.first_mem
  exact record_depth ((hr _ h₁ h₂.le).hit hj) (by unfold stored;omega) hd

theorem Accurate.of_region (h : Accurate J G ρ w s L B D) (hx : J.Region G ρ s L B x)
    (hl : H ≤ stored L B) (hn : ∀ c ∈ J.cuts, Window H (ρ c.lower s x) c.edge) :
    allNear J D x H = true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact (h.query_iff hc hl).mpr ⟨by rw [h.complete hc hx];rfl,hn c hc⟩

theorem Accurate.region_active (h : Accurate J G ρ w s L B D) (hJ : J.Legal G f)
    (hr : RPTS G f ρ) (hx : J.Region G ρ s L B x)
    (hh : ∀ c ∈ J.cuts, ¬ Avoids (ρ c.lower s x) c.edge) :
    ∃ d, offset J D L B x = some d := by
  have hn := h.of_region hx (H := width L B) (by unfold stored;omega)
    (fun c hc => hx.window hJ hr hc (hJ.lower hc).1 (hJ.lower hc).2.1.le
      (fun ha => ha) (hh c hc))
  rw [offset,ite_eq_left hn]
  exact Option.isSome_iff_exists.mp (List.all_eq_true.mp hn _ J.first_mem)

theorem Accurate.time (h : Accurate J G ρ w s L B D) (hJ : J.Legal G f) (hr : RPTS G f ρ)
    (hx : J.Region G ρ s L B x) (hd : offset J D L B x = some d) :
    d ≤ (ρ J.full s x).length ∧ (ρ J.full s x).length ≤ d + (L+B) :=
  hx.time hJ hr J.first_mem
    (h.near (by unfold stored;omega) (offset_active hd) J.first_mem).touch (h.depth hJ hr hd)

theorem Accurate.neighbor_safe (h : Accurate J G ρ w s L B D) (hJ : J.Legal G f)
    (hr : RPTS G f ρ) (hx : offset J D L B x = some d)
    (hc : c ∈ J.cuts) (he : (G.without J.full).adj y x)
    (hy : D y c.lower = some r) (hf : locate r.val.hops c.edge r.trail = none) :
    Avoids (ρ c.lower s y) c.edge := by
  obtain ⟨hj,rfl⟩ := h.sound hc hy
  have hn := h.near (by unfold stored;omega) (offset_active hx) hc
  obtain ⟨hv,hf',_⟩ := hJ.lower hc
  have hk := hr _ hv hf'.le
  have hq := hk.hit hj
  have hp := hk.hit ((hq.walk.append (.single (hJ.sub hc he))).reach)
  by_contra ha
  have hu : (ρ c.lower s y).length ≤ (ρ c.lower s x).length + 1 := by
    simpa using hq.min _ (hp.walk.append (.single ((G.without c.lower).symm (hJ.sub hc he))))
  have hh := (locate_some (hops := (ρ c.lower s y).length)).mpr (window_iff.mp (hn.transfer hp.walk hp hq.walk hu ha))
  change locate (ρ c.lower s y).length c.edge (tail (width L B + 1 + 1) (ρ c.lower s y)) = none at hf
  rw [hf] at hh
  contradiction

end RestorableShortestPaths.Distributed.Truncated
