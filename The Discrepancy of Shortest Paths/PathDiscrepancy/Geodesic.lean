import PathDiscrepancy.Join
import PathDiscrepancy.Erase
import PathDiscrepancy.EdgeProof

/-! Every nonempty interval of a uniquely minimizing walk is itself
uniquely minimizing. This proof does not require symmetry or positivity.
For positive weights it suffices to minimize over simple paths. -/
namespace PathDiscrepancy.Ordered
variable {V R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {p q : List V} {x y : V}

structure Geodesic (a : V → V → Prop) (w : V → V → R) (p : List V) : Prop where
  chain : p.IsChain a
  simple : p.Nodup
  strict : ∀ s t, p.head? = some s → p.getLast? = some t →
    ∀ q, route a s t q → q ≠ p → cost w p < cost w q

theorem geodesic (pos : ∀ u v, a u v → 0 < w u v) (h : uniqueSimple a w x y p) :
    Geodesic a w p := by
  refine ⟨h.1.2.2,h.2.1,?_⟩
  intro s t hs ht q hq ne
  have e := Option.some.inj (hs.symm.trans h.1.1)
  have f := Option.some.inj (ht.symm.trans h.1.2.1)
  subst s t
  exact unique_walk pos h hq ne

omit [IsStrictOrderedRing R] in
theorem Geodesic.eq (h : Geodesic a w p) (g : Geodesic a w q)
    (i : p.head? = some x) (j : p.getLast? = some y)
    (k : q.head? = some x) (l : q.getLast? = some y) : p = q := by
  by_contra ne
  exact (h.strict _ _ i j q ⟨k,l,g.chain⟩ (Ne.symm ne)).not_ge
    (g.strict _ _ k l p ⟨i,j,h.chain⟩ ne).le

omit [IsStrictOrderedRing R] in
theorem Geodesic.rev (h : Geodesic a w p) (sym : ∀ u v, a u v → a v u)
    (ws : ∀ u v, w u v = w v u) : Geodesic a w p.reverse := by
  refine ⟨List.isChain_reverse.mpr (h.chain.imp (fun {_ _} e => sym _ _ e)),
    (by simpa using h.simple : p.reverse.Nodup),?_⟩
  intro s t hs ht q hq ne
  rw [List.head?_reverse] at hs
  rw [List.getLast?_reverse] at ht
  have neq : q.reverse ≠ p := by
    intro eq
    exact ne (by rw [← eq,List.reverse_reverse])
  have lt := h.strict _ _ ht hs _ (route_reverse sym hq) neq
  rw [cost_reverse w ws] at lt ⊢
  exact lt

theorem Geodesic.infix (h : Geodesic a w p) (seg : q <:+: p) : Geodesic a w q := by
  refine ⟨h.chain.infix seg,h.simple.sublist seg.sublist,?_⟩
  intro s t start stop z hz ne
  obtain ⟨l,r,rfl⟩ := seg
  let left := l ++ [s]
  let right := t::r
  obtain ⟨u,hu⟩ : ∃ u, left.head? = some u := by
    cases l with
    | nil => exact ⟨s,rfl⟩
    | cons x l => exact ⟨x,rfl⟩
  obtain ⟨v,hv⟩ : ∃ v, right.getLast? = some v := by
    exact Option.ne_none_iff_exists'.mp (by simp)
  have first : route a u s left := by
    obtain ⟨d,e⟩ := List.head?_eq_some_iff.mp start
    refine ⟨hu,by simp [left],h.chain.infix ?_⟩
    exact ⟨[],d ++ r,by simp [left,e]⟩
  have last : route a t v right := by
    obtain ⟨d,e⟩ := List.getLast?_eq_some_iff.mp stop
    refine ⟨rfl,hv,h.chain.infix ?_⟩
    exact ⟨l ++ d,[],by simp [right,e]⟩
  have join : ∀ f, route a s t f → route a u v (l ++ f ++ r) ∧
      cost w (l ++ f ++ r) = cost w left + cost w f + cost w right := by
    intro f hf
    have a1 : glue left f = l ++ f := by simp [left,glue]
    have mid := route_glue first hf
    have mc := cost_glue w first hf
    rw [a1] at mid mc
    have a2 : glue (l ++ f) right = l ++ f ++ r := by
      obtain ⟨d,e⟩ := List.getLast?_eq_some_iff.mp hf.2.1
      rw [e,← List.append_assoc,glue_eq]
      simp
    rw [← a2,cost_glue _ mid last,mc]
    exact ⟨route_glue mid last,rfl⟩
  obtain ⟨orig,oc⟩ := join q ⟨start,stop,h.chain.infix ⟨l,r,rfl⟩⟩
  obtain ⟨alt,ac⟩ := join z hz
  have diff : l ++ z ++ r ≠ l ++ q ++ r := by simpa using ne
  have lt := h.strict _ _ orig.1 orig.2.1 _ alt diff
  simpa only [oc,ac,add_lt_add_iff_right,add_lt_add_iff_left] using lt

end PathDiscrepancy.Ordered
