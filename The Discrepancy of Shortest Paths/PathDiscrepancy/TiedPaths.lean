import PathDiscrepancy.TieMetric
import PathDiscrepancy.Graphs

/-! Return to the original prices after making a common choice. The
chosen paths minimize the original cost even against walks with cycles. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w d : V → V → R} {s t : V} {p : List V}

def Shortest (a : V → V → Prop) (w : V → V → R) (s t : V) (p : List V) :=
  route a s t p ∧ p.Nodup ∧ ∀ q, route a s t q → cost w p ≤ cost w q

theorem Resolves.geodesic (hd : Resolves a w d) (hp : uniqueSimple a d s t p) :
    Geodesic a d p := by
  refine ⟨hp.1.2.2,hp.2.1,?_⟩
  intro x y i j q hq ne
  have xs := Option.some.inj (i.symm.trans hp.1.1)
  have yt := Option.some.inj (j.symm.trans hp.1.2.1)
  subst x y
  obtain ⟨r,hr,nr,le,rigid⟩ := simplify_walk hd.weak hq
  by_cases e : r = p
  · subst r
    exact lt_of_le_of_ne le (fun eq => ne (rigid hd.cycles eq).symm)
  exact (hp.2.2 r hr nr e).trans_le le

theorem Resolves.shortest (hd : Resolves a w d) (nn : NoNegative a w)
    (hp : uniqueSimple a d s t p) : Shortest a w s t p := by
  refine ⟨hp.1,hp.2.1,?_⟩
  intro q hq
  obtain ⟨r,hr,nr,le,_⟩ := simplify_walk nn hq
  by_contra! lt
  have less := le.trans_lt lt
  have ne : r ≠ p := fun e => less.ne (congrArg (cost w) e)
  exact lt_asymm (hd.strict r p nr hp.2.1 less) (hp.2.2 _ hr nr ne)

theorem Resolves.exists_path [Fintype V] (hd : Resolves a w d)
    (reach : ∃ q, route a s t q) : ∃ p, uniqueSimple a d s t p := by
  classical
  let W := words V (Fintype.card V)
  let S := W.filter (fun q => route a s t q ∧ q.Nodup)
  have mem : ∀ q, route a s t q → q.Nodup → q ∈ S :=
    fun q r nq => mem_filter.mpr ⟨words_mem q _ (length_bound nq),r,nq⟩
  obtain ⟨r,hr⟩ := reach
  obtain ⟨q,hq,nq,_⟩ := simplify_walk hd.weak hr
  obtain ⟨u,hu,low⟩ := exists_min_image S (cost d) ⟨q,mem q hq nq⟩
  obtain ⟨_,ru,nu⟩ := mem_filter.mp hu
  exact ⟨u,ru,nu,fun z rz nz ne =>
    lt_of_le_of_ne (low _ (mem z rz nz))
      (hd.apart u z ⟨nu,nz,ru.1.trans rz.1.symm,ne.symm⟩)⟩

omit [IsStrictOrderedRing R] in
theorem Shortest.eq_of_unique (h : Shortest a w s t p)
    {q : List V} (hq : uniqueSimple a w s t q) : p = q := by
  by_contra ne
  exact (hq.2.2 p h.1 h.2.1 ne).not_ge (h.2.2 q hq.1)

end PathDiscrepancy.Ordered
