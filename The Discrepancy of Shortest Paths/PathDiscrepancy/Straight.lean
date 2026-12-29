import PathDiscrepancy.Suppress

/-! A straight-line drawing on the retained sites. All edges are oriented
from smaller to larger horizontal coordinate for the geometric checks.
A point of the open segment is given by its horizontal coordinate. -/
namespace PathDiscrepancy.Grid
open Finset
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {E : Finset Edge} {ψ : ℕ → R} {K : Finset (Site C)}
variable {p q u v : Site C} {z : R × R} {e : Edge}

def xy (p : Site C) : R × R := (p.1.val,p.2)

def interior (p q : Site C) (z : R × R) :=
  p.1.val < z.1 ∧ z.1 < q.1.val ∧ z.2 = p.2 + (z.1 - p.1.val) * rise p q

def keepsHits (ψ : ℕ → R) (E : Finset Edge) (K : Finset (Site C)) :=
  ∀ e ∈ E, ∀ f ∈ E, ∀ z, hit ψ e f z → ∃ r ∈ K, xy r = z

structure Plane (E : Finset Edge) (ψ : ℕ → R) (K : Finset (Site C)) : Prop where
  injective : Function.Injective (@xy R C)
  ends : ∀ p q, segment E ψ (· ∈ K) p q → p ∈ K ∧ q ∈ K ∧ p.1.val < q.1.val
  clear : ∀ p q, segment E ψ (· ∈ K) p q → ∀ r ∈ K, ¬interior p q (xy r)
  disjoint : ∀ p q u v, segment E ψ (· ∈ K) p q → segment E ψ (· ∈ K) u v →
    ∀ z, interior p q z → interior u v z → p = u ∧ q = v

theorem on_original (sec : sectionOf ψ e (· ∈ K) p q) (i : interior p q z) :
    ∃ t : R, 0 < t ∧ t < 1 ∧ point ψ e t = z := by
  obtain ⟨h,mp,mq,_⟩ := sec
  have slope : rise p q = grade ψ e := by rw [mp,mq]; exact rise_mark _ _ h.2.1
  obtain ⟨l,r,eq⟩ := i
  rw [slope] at eq
  have hy : p.2 = (e.1.2:R) + ψ e.1.1 + (p.1.val - e.1.1) * grade ψ e := congrArg Prod.snd mp
  refine ⟨z.1 - (e.1.1:R),sub_pos.mpr (h.1.trans_lt l),?_,?_⟩
  · linarith [h.2.2]
  apply Prod.ext
  · change (e.1.1:R) + (z.1 - e.1.1) = z.1
    ring
  · change (e.1.2:R) + ψ e.1.1 + (z.1 - e.1.1) * grade ψ e = z.2
    rw [eq,hy]
    ring

theorem clear_segment (h : segment E ψ (· ∈ K) p q) (r : Site C)
    (hr : r ∈ K) (i : interior p q (xy r)) : False := by
  obtain ⟨e,_,sec⟩ := h
  obtain ⟨t,_,_,eq⟩ := on_original (K := K) (e := e) (ψ := ψ) sec i
  have et : t = r.1.val - e.1.1 := by
    have : (e.1.1:R) + t = r.1.val := congrArg Prod.fst eq
    linarith
  rw [et,mark_point] at eq
  have er : mark ψ e r.1 = r := Prod.ext rfl (congrArg (@Prod.snd R R) eq)
  exact sec.2.2.2.2.2 r.1 i.1 i.2.1 (er.symm ▸ hr)

omit [IsStrictOrderedRing R] in
theorem same_source (h : sectionOf ψ e (· ∈ K) p q) (g : sectionOf ψ e (· ∈ K) u v)
    (i : interior p q z) (j : interior u v z) : p = u ∧ q = v := by
  obtain ⟨_,mp,mq,hp,hq,pg⟩ := h
  obtain ⟨_,mu,mv,hu,hv,ug⟩ := g
  have left : p.1.val = u.1.val := by
    rcases lt_trichotomy p.1.val u.1.val with l|l|l
    · exact (pg u.1 l (j.1.trans i.2.1) hu).elim
    · exact l
    exact (ug p.1 l (i.1.trans j.2.1) hp).elim
  have right : q.1.val = v.1.val := by
    rcases lt_trichotomy q.1.val v.1.val with l|l|l
    · exact (ug q.1 (j.1.trans i.2.1) l hq).elim
    · exact l
    exact (pg v.1 (i.1.trans j.2.1) l hv).elim
  exact ⟨mp.trans ((congrArg (mark ψ e) (Subtype.ext left)).trans mu.symm),
    mq.trans ((congrArg (mark ψ e) (Subtype.ext right)).trans mv.symm)⟩

theorem plane (keep : keepsHits ψ E K) : Plane E ψ K := by
  refine ⟨?_,?_,fun _ _ h => clear_segment h,?_⟩
  · intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd R R) h)
  · rintro x y ⟨_,_,span,mx,my,hx,hy,_⟩
    exact ⟨mx.symm ▸ hx,my.symm ▸ hy,span.2.1⟩
  intro p q u v h g z i j
  have avoid := clear_segment h
  obtain ⟨e,he,sec⟩ := h
  obtain ⟨f,hf,sec'⟩ := g
  by_cases eq : e = f
  · subst f
    exact same_source (ψ := ψ) (e := e) (K := K) sec sec' i j
  obtain ⟨t,pt,lt,et⟩ := on_original (e := e) (ψ := ψ) (K := K) sec i
  obtain ⟨s,ps,ls,es⟩ := on_original (e := f) (ψ := ψ) (K := K) sec' j
  obtain ⟨r,hr,er⟩ := keep e he f hf z ⟨eq,t,s,pt,lt,ps,ls,et,es⟩
  exact (avoid r hr (er.symm ▸ i)).elim

end PathDiscrepancy.Grid
