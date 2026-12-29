import LocalError.Packing

namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s t : V} {H : Finset (Sym2 V)}

theorem missing_zero (p : N.G.Walk s t) (h : missing H p = 0) : Uses H p := by
  intro e he
  by_contra hn
  have hm : e ∈ p.edges.filter (fun e => decide (e ∉ H)) :=
    List.mem_filter.mpr ⟨he,decide_eq_true hn⟩
  exact (Nat.ne_of_gt (List.length_pos_of_mem hm)) h

/-- Remove available ends before charging the path. Each exposed
endpoint has a missing incident edge, independent of the tie order. -/
theorem trim (p : N.G.Walk s t) (hm : 0 < missing H p) :
    ∃ (u v : V) (l : N.G.Walk s u) (q : N.G.Walk u v) (r : N.G.Walk v t),
      p = l.append (q.append r) ∧ Uses H l ∧ Uses H r ∧
      (∃ a, N.G.Adj u a ∧ s(u,a) ∉ H ∧ s(u,a) ∈ p.edges) ∧
      (∃ b, N.G.Adj v b ∧ s(v,b) ∉ H ∧ s(v,b) ∈ p.edges) := by
  obtain ⟨u,l,z,hp,hl,h1⟩ := cut p 0 hm
  subst p
  rw [missing_append,hl] at hm
  obtain ⟨v,r,q,hz,hr,b,hb,he,hw⟩ := cut (H := H) z.reverse 0 (by rw [missing_reverse]; omega)
  have eq : z = q.reverse.append r.reverse := by simpa using congrArg Walk.reverse hz
  refine ⟨u,v,l,q.reverse,r.reverse,by rw [eq],missing_zero _ hl,
    (missing_zero _ hr).reverse,h1,b,hb,he,?_⟩
  rw [Walk.edges_append,List.mem_append]
  exact Or.inr (by simpa using hw)

end LocalError.Network
