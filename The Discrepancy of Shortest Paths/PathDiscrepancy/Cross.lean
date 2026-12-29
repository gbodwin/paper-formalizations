import PathDiscrepancy.Prefixes

/-! Two ends of a residual interval. Crossing edges may be traversed in
either direction. Virtual edges are used only for an upper bound. -/
namespace PathDiscrepancy
open Finset
variable {V : Type*}

def edgeCount (f : V × V → Bool) (p : List V) := ((pairs p).filter f).length

theorem append_count (f : V × V → Bool) (a b : List V) :
    edgeCount f (a ++ b) ≤ edgeCount f a + edgeCount f b + 1 := by
  induction a with
  | nil => simp [edgeCount,pairs]
  | cons x a ih =>
    cases a with
    | nil =>
      cases b with
      | nil => simp [edgeCount,pairs]
      | cons y b =>
        cases h : f (x,y) <;> simp [edgeCount,pairs,h]
    | cons y a =>
      cases h : f (x,y) <;> simp only [edgeCount,List.cons_append,pairs,
        List.filter_cons,h,↓reduceIte,List.length_cons,Bool.false_eq_true] at * <;> omega

variable [DecidableEq V]

def crosses (Z : Finset V) (e : V × V) :=
  decide ((e.1 ∈ Z ∧ e.2 ∉ Z) ∨ (e.1 ∉ Z ∧ e.2 ∈ Z))

theorem no_cross (Z : Finset V) (p : List V) (h : ∀ x ∈ p, ∀ y ∈ p, x ∈ Z ↔ y ∈ Z) :
    edgeCount (crosses Z) p = 0 := by
  suffices (pairs p).filter (crosses Z) = [] by simp [edgeCount,this]
  apply List.filter_eq_nil_iff.mpr
  intro e he
  have sub := ((pair_mem e p).mp he).subset
  have eq := h e.1 (sub (by simp)) e.2 (sub (by simp))
  simp [crosses,eq]

theorem two_ends (Z : Finset V) (p : List V) (nd : p.Nodup)
    (seg : retain Z p <:+: p) : edgeCount (crosses Z) p ≤ 2 := by
  let t := retain Z p
  obtain ⟨a,b,e⟩ := seg
  change a ++ t ++ b = p at e
  have nd' : (a ++ t ++ b).Nodup := e.symm ▸ nd
  obtain ⟨left,_,dis⟩ := List.nodup_append.mp nd'
  have dis' := (List.nodup_append.mp left).2.2
  have inside : ∀ x ∈ t, x ∈ Z := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have outside : ∀ x ∈ a ++ b, x ∉ Z := by
    intro x hx hz
    have xp : x ∈ p := by rw [← e]; simp at hx ⊢; tauto
    have xt : x ∈ t := List.mem_filter.mpr ⟨xp,decide_eq_true hz⟩
    rcases List.mem_append.mp hx with h|h
    · exact dis' x h x xt rfl
    · exact dis x (List.mem_append.mpr (.inr xt)) x h rfl
  have ha := no_cross Z a (fun x hx y hy => iff_of_false
    (outside x (List.mem_append.mpr (.inl hx))) (outside y (List.mem_append.mpr (.inl hy))))
  have hb := no_cross Z b (fun x hx y hy => iff_of_false
    (outside x (List.mem_append.mpr (.inr hx))) (outside y (List.mem_append.mpr (.inr hy))))
  have ht := no_cross Z t (fun x hx y hy => iff_of_true (inside x hx) (inside y hy))
  have h1 := append_count (crosses Z) a t
  have h2 := append_count (crosses Z) (a ++ t) b
  rw [← e]
  omega

end PathDiscrepancy
