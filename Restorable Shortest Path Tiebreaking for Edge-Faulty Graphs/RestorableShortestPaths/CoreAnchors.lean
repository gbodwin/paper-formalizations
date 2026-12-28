import RestorableShortestPaths.CorePreserver

/-!
# Last reference vertices for replacement paths

A mark stores two hop distances: the distance to v and the distance to the
last vertex on a reference path encountered by the chosen route to v. We
use possibly different outgoing trees at the two endpoints. No reversal
agreement or perturbation assumption enters the interval argument.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G : Graph V} {s t u v x y z : V}
  {p q a b l r : Route V} {e : Arc V}

theorem Walk.end_eq (hp : Walk G s x p) (hq : Walk G s y p) : x = y := by
  induction hp with
  | nil => exact hq.nil_eq
  | cons _ _ ih => exact ih hq.uncons.2.2

theorem Walk.start_eq (hp : Walk G x s p) (hq : Walk G y s p) : x = y :=
  hp.reverse.end_eq hq.reverse

theorem Walk.end_mem (hp : Walk G s t p) (hne : p ≠ []) : t ∈ p.map Prod.snd := by
  induction hp with
  | nil => contradiction
  | @cons s v t p ha hw ih =>
    by_cases h : p = []
    · subst p
      rw [hw.nil_eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem Walk.arc_ends (hp : Walk G s t p) (he : (x,y) ∈ p) :
    x ∈ vertices t p ∧ y ∈ vertices t p := ⟨mem_source he _,hp.mem_target he⟩

theorem Shortest.unique_level (hp : Shortest G s t p)
    (hx : x ∈ vertices t p) (hy : y ∈ vertices t p)
    (ha : Shortest G s x a) (hb : Shortest G s y b) (he : a.length = b.length) : x = y := by
  obtain ⟨c,d,hcd,hc,hd⟩ := hp.walk.cutVertex hx
  obtain ⟨e,f,hef,h₁,h₂⟩ := hp.walk.cutVertex hy
  have hsc : Shortest G s x c := (show Shortest G s t (c ++ d) by rwa [← hcd]).left hc hd
  have hse : Shortest G s y e := (show Shortest G s t (e ++ f) by rwa [← hef]).left h₁ h₂
  have hl : c.length = e.length := by
    have := hsc.min _ ha.walk
    have := ha.min _ hc
    have := hse.min _ hb.walk
    have := hb.min _ h₁
    omega
  have hce := List.append_inj_left (hcd.symm.trans hef) hl
  exact hc.end_eq (hce.symm ▸ h₁)

theorem Shortest.unique_level_right (hp : Shortest G s t p)
    (hx : x ∈ vertices t p) (hy : y ∈ vertices t p)
    (ha : Shortest G t x a) (hb : Shortest G t y b) (he : a.length = b.length) : x = y := by
  obtain ⟨c,d,hcd,hc,hd⟩ := hp.walk.cutVertex hx
  obtain ⟨e,f,hef,h₁,h₂⟩ := hp.walk.cutVertex hy
  have hsc := ((show Shortest G s t (c ++ d) by rwa [← hcd]).right hc hd).reverse
  have hse := ((show Shortest G s t (e ++ f) by rwa [← hef]).right h₁ h₂).reverse
  have hl : d.length = f.length := by
    have := hsc.min _ ha.walk
    have := ha.min _ hd.reverse
    have := hse.min _ hb.walk
    have := hb.min _ h₂.reverse
    simp only [rev_length] at *
    omega
  have hdf := List.append_inj_right' (hcd.symm.trans hef) hl
  exact hd.start_eq (hdf.symm ▸ h₂)

theorem Shortest.slot (hp : Shortest G s t (l ++ (u,v)::r)) :
    Shortest G s u l ∧ G.adj u v ∧ Shortest G v t r ∧
      Shortest G s v (l ++ [(u,v)]) ∧ Shortest G u t ((u,v)::r) := by
  obtain ⟨w,hl,hr⟩ := hp.walk.split
  obtain ⟨rfl,ha,hq⟩ := hr.uncons
  have h' : Shortest G s t ((l ++ [(w,v)]) ++ r) := by simpa
  exact ⟨hp.left hl hr,ha,h'.right (hl.append (.single ha)) hq,
    h'.left (hl.append (.single ha)) hq,hp.right hl hr⟩

theorem Walk.avoid_before (hw : Walk G s x q) (hu : Shortest G s u a) (hv : Shortest G s v b)
    (h₁ : q.length ≤ a.length) (h₂ : q.length ≤ b.length) : Avoids q (u,v) := by
  constructor
  · intro he
    obtain ⟨c,d,rfl,hc,_,_⟩ := hw.cutArc he
    have := hu.min _ hc
    rw [List.length_append,List.length_cons] at h₁
    omega
  · intro he
    obtain ⟨c,d,rfl,hc,_,_⟩ := hw.cutArc he
    have := hv.min _ hc
    rw [List.length_append,List.length_cons] at h₂
    omega

namespace Replacement

structure Mark where
  dist : Nat
  pivot : Nat
  deriving Repr, DecidableEq

variable {T : V → Prop} {m n : Mark}

def Anchored (G : Graph V) (T : V → Prop) (s x : V) (p : Route V) (m : Mark) : Prop :=
  Shortest G s x p ∧ m.dist = p.length ∧
    ∃ z a b, p = a ++ b ∧ Walk G s z a ∧ Walk G z x b ∧ T z ∧ m.pivot = a.length ∧
      ∀ e ∈ b, ¬ T e.2

def Witness (G : Graph V) (T : V → Prop) (s x : V) (m : Mark) : Prop :=
  ∃ p, Anchored G T s x p m

def On (t : V) (p : Route V) (x : V) : Prop := x ∈ vertices t p

structure Correct (G : Graph V) (T : V → Prop) (s : V) (M : V → Option Mark) : Prop where
  complete : ∀ {x}, Reach G s x → ∃ m, M x = some m
  sound : ∀ {x m}, M x = some m → Witness G T s x m

theorem Anchored.here (hp : Shortest G s x p) (ht : T x) :
    Anchored G T s x p ⟨p.length,p.length⟩ :=
  ⟨hp,rfl,x,p,[],(List.append_nil _).symm,hp.walk,.nil _,ht,rfl,by simp⟩

theorem Anchored.next (h : Anchored G T s x p m) (hp : Shortest G s y (p ++ [(x,y)]))
    (ht : ¬ T y) : Anchored G T s y (p ++ [(x,y)]) ⟨m.dist+1,m.pivot⟩ := by
  obtain ⟨_,hd,z,a,b,rfl,ha,hb,hz,hi,hn⟩ := h
  have hxy := hp.walk.mem_adj (e := (x,y)) (List.mem_append_right _ List.mem_cons_self)
  refine ⟨hp,by simp [hd,Nat.add_assoc],z,a,b ++ [(x,y)],List.append_assoc _ _ _,ha,
    hb.append (.single hxy),hz,hi,?_⟩
  exact List.forall_mem_append.mpr ⟨hn,by simpa⟩

theorem Witness.shortest (h : Witness G T s x m) : ∃ q, Shortest G s x q ∧ m.dist = q.length := by
  obtain ⟨q,hq,hd,_⟩ := h
  exact ⟨q,hq,hd⟩

theorem Witness.dist (h : Witness G T s x m) (hp : Shortest G s x p) : m.dist = p.length := by
  obtain ⟨q,hq,hd⟩ := h.shortest
  exact hd.trans (Nat.le_antisymm (hq.min _ hp.walk) (hp.min _ hq.walk))

theorem Witness.at_pivot (h : Witness G T s x m) : m.pivot = m.dist ↔ T x := by
  obtain ⟨p,_,hd,z,a,b,rfl,_,hb,hz,hi,hn⟩ := h
  rw [List.length_append] at hd
  by_cases he : b = []
  · subst b
    rw [← hb.nil_eq]
    simp only [List.length_nil] at hd
    exact ⟨fun _ => hz,fun _ => by omega⟩
  · obtain ⟨e,hm,hend⟩ := List.mem_map.mp (hb.end_mem he)
    have hne : b.length ≠ 0 := fun hl => he (List.eq_nil_of_length_eq_zero hl)
    exact ⟨fun h => False.elim (by omega),fun ht => False.elim (hn e hm (hend.symm ▸ ht))⟩

theorem Witness.usable (h : Witness G T s x m) (hu : Shortest G s u a)
    (hv : Shortest G s v b) (htu : T u) (htv : T v)
    (h₁ : m.pivot ≤ a.length) (h₂ : m.pivot ≤ b.length) :
    ∃ q, Walk (G.delete (u,v)) s x q ∧ q.length = m.dist := by
  obtain ⟨p,hp,hd,z,c,d,rfl,hc,_,_,hi,hn⟩ := h
  refine ⟨_,hp.walk.delete (avoids_append.mpr ⟨hc.avoid_before hu hv (by omega) (by omega),?_⟩),hd.symm⟩
  exact ⟨fun he => hn _ he htv,fun he => hn _ he htu⟩

theorem Witness.order (hp : Shortest G s t p)
    (hl : Witness G (On t p) s x m) (hr : Witness G (On t p) t x n) :
    m.pivot + n.pivot ≤ p.length := by
  obtain ⟨_,hs,_,z,a,b,rfl,ha,hb,hz,hi,_⟩ := hl
  obtain ⟨_,ht,_,w,c,d,rfl,hc,hd,hw,hj,_⟩ := hr
  obtain ⟨a',b',heq,ha',hb'⟩ := hp.walk.cutVertex hz
  obtain ⟨c',d',heq',hc',hd'⟩ := hp.walk.cutVertex hw
  have h₁ := (hs.left ha hb).min _ ha'
  have h₂ := (ht.left hc hd).min _ hd'.reverse
  have h₃ := hs.min _ (hc'.append hd)
  have h₄ := ht.min _ (hb'.reverse.append hb)
  have h₅ := congrArg List.length heq
  have h₆ := congrArg List.length heq'
  simp only [List.length_append,rev_length] at h₂ h₃ h₄ h₅ h₆
  omega

end Replacement

end RestorableShortestPaths
