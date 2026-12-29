import LocalError.Coordinates

namespace LocalError.Scan
variable {I : Type}

theorem row_present (w : I → ℚ) (keep : I → Bool) {e : I} (he : keep e)
    (l r : List I) (a : ℚ) :
    Row.mk e (w e) (a+(l.map w).sum) ∈ layout w keep a (l ++ e::r) := by
  induction l generalizing a with
  | nil => simp [layout,he]
  | cons x l ih =>
    rw [List.cons_append,layout,List.map_cons,List.sum_cons,← add_assoc]
    cases keep x <;> simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons] <;>
      first | exact ih _ | exact Or.inr (ih _)

end LocalError.Scan

namespace LocalError.Network
open Scan SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s t : V}

def Tagged (N : Network V) {s t : V} (p : N.G.Walk s t) (u : Sym2 V → V)
    (r : Row (Sym2 V)) :=
  N.Start p r.key (u r.key) r.pos ∧ (r.cost : ℝ) = N.w r.key

omit [DecidableEq V] in
theorem tags {p : N.G.Walk s t} (hs : N.Short p)
    {w : Sym2 V → ℚ} (hw : ∀ e ∈ p.edges, (w e : ℝ) = N.w e)
    (keep : Sym2 V → Bool) (u : Sym2 V → V) (x : Sym2 V → ℝ)
    (h : ∀ e ∈ p.edges, keep e → N.Start p e (u e) (x e)) :
    ∀ a ∈ layout w keep 0 p.edges, N.Tagged p u a := by
  intro a ha
  have hk : a.key ∈ keys (layout w keep 0 p.edges) := List.mem_map_of_mem ha
  rw [layout_keys] at hk
  obtain ⟨he,hm⟩ := List.mem_filter.mp hk
  have hn : (keys (layout w keep 0 p.edges)).Nodup := by
    rw [layout_keys];exact hs.distinct.filter _
  have start := h _ he hm
  obtain ⟨v,adj,l,r,eq,ep,hx⟩ := start
  have hspl : p.edges = l.edges ++ a.key :: r.edges := by
    rw [ep,Walk.edges_append,Walk.edges_cons,← eq]
  have hr := row_present w keep hm l.edges r.edges 0
  rw [← hspl] at hr
  have hrow := List.inj_on_of_nodup_map hn ha hr rfl
  have hw' : ∀ e ∈ l.edges, (w e : ℝ) = N.w e :=
    fun e h' => hw e (by rw [hspl];exact List.mem_append_left _ h')
  have hc : ((l.edges.map w).sum : ℝ) = N.cost l := by
    have aux (b : List (Sym2 V)) (h : ∀ e ∈ b, (w e : ℝ) = N.w e) :
        ((b.map w).sum : ℝ) = (b.map N.w).sum := by
      induction b with
      | nil => simp
      | cons e b ih =>
        simp only [List.map_cons,List.sum_cons,Rat.cast_add,h e (by simp)]
        rw [ih (fun z hz => h z (by simp [hz]))]
    exact aux _ hw'
  have hpos : (a.pos : ℝ) = x a.key := by
    have h' := congrArg Row.pos hrow
    rw [h']
    simp [hc,hx]
  have hcost : a.cost = w a.key := congrArg Row.cost hrow
  refine ⟨?_,by rw [hcost];exact hw _ he⟩
  rw [hpos]
  exact ⟨v,adj,l,r,eq,ep,hx⟩

variable [Fintype V] {u : Sym2 V → V} {p : N.G.Walk s t}

omit [DecidableEq V] in
theorem Tagged.test {a b : Row (Sym2 V)} (ha : N.Tagged p u a) (hb : N.Tagged p u b)
    (hs : N.Short p) (α : ℚ) :
    2*α*a.cost < |b.pos-a.pos| ↔
    ¬N.Route univ (u a.key) (u b.key) (2*(α:ℝ)*N.w a.key) := by
  rw [ha.1.threshold hb.1 hs,not_le,← ha.2]
  exact_mod_cast Iff.rfl
end LocalError.Network
