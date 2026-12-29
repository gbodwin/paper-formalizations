import LocalError.Executable

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s t u v : V}

theorem Short.reduced {p : N.G.Walk s t} (h : N.Short p) [DecidableEq V] : p.bypass.edges = p.edges := by
  classical
  have aux {a b : List (Sym2 V)} (sub : a.Sublist b) :
      a = b ∨ (a.map N.w).sum < (b.map N.w).sum := by
    induction sub with
    | slnil => exact .inl rfl
    | cons e _ ih =>
      right
      rw [List.map_cons,List.sum_cons]
      rcases ih with eq|lt
      · rw [eq];exact lt_add_of_pos_left _ (N.pos e)
      · exact lt.trans (lt_add_of_pos_left _ (N.pos e))
    | cons_cons e _ ih =>
      rcases ih with eq|lt
      · exact .inl (congrArg (List.cons e) eq)
      · right
        simp only [List.map_cons,List.sum_cons]
        exact add_lt_add_right lt _
  have he := (aux p.edges_bypass_sublist_edges).resolve_right (not_lt.mpr (h p.bypass))
  exact he

theorem Short.distinct {p : N.G.Walk s t} (h : N.Short p) : p.edges.Nodup := by
  classical
  rw [← h.reduced]
  exact p.bypass_isPath.isTrail.edges_nodup

variable [Fintype V]

theorem prefixRoute (l : N.G.Walk s u) (r : N.G.Walk u t)
    (m : N.G.Walk s v) (q : N.G.Walk v t) (eq : l.append r = m.append q) :
    N.Route univ u v |N.cost m - N.cost l| := by
  induction l generalizing v with
  | nil =>
    rw [cost_nil,sub_zero,abs_of_nonneg (cost_nonneg m)]
    exact ⟨m,fun _ _ => mem_univ _,le_rfl⟩
  | @cons s x u a l ih =>
    cases m with
    | nil =>
      rw [cost_nil,zero_sub,abs_neg,abs_of_nonneg (cost_nonneg _)]
      exact Route.symm ⟨.cons a l,fun _ _ => mem_univ _,le_rfl⟩
    | @cons _ y _ b m =>
      rw [Walk.cons_append,Walk.cons_append] at eq
      obtain ⟨hx,he⟩ := Walk.cons.inj eq
      subst y
      rw [cost_cons,cost_cons,add_sub_add_left_eq_sub]
      exact ih r m q (eq_of_heq he)

theorem Start.threshold {e f : Sym2 V} {a b r : ℝ} {p : N.G.Walk s t}
    (h1 : N.Start p e u a) (h2 : N.Start p f v b) (hs : N.Short p) :
    N.Route univ u v r ↔ |b-a| ≤ r := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := h1.near h2 hs h
    rw [abs_le]
    constructor <;> linarith
  · intro h
    obtain ⟨i,hi,l,lr,_,hp,ha⟩ := h1
    obtain ⟨j,hj,m,mr,_,hq,hb⟩ := h2
    apply Route.weaken (prefixRoute l (.cons hi lr) m (.cons hj mr) (hp.symm.trans hq))
    rwa [ha,hb]
end LocalError.Network
