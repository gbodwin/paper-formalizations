import LocalError.Preserver
import LocalError.Unit

/-! L946–949. The subdivided tree bounds the edges in *every* minimum
connected spanning subgraph, even if the optimizer is not unique. -/
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {H U : Finset (Sym2 V)} {x y : V}

private def linked (N : Network V) (H : Finset (Sym2 V)) (a b : V) :=
  ∃ p : N.G.Walk a b, Uses H p

private theorem linked.rev (h : linked N H x y) : linked N H y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,fun e he => hp _ (by simpa using he)⟩

private theorem linked.chain {z : V} (h : linked N H x y) (k : linked N H y z) :
    linked N H x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.append q,fun e he => (List.mem_append.mp (Walk.edges_append p q ▸ he)).elim
    (hp e) (hq e)⟩

private theorem linked.inc (h : linked N H x y) (hi : H ⊆ U) : linked N U x y := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun e he => hi (hp e he)⟩

private theorem sides [DecidableEq V] (x y : V) {v t : V} (p : N.G.Walk v t) (hu : Uses H p) (h : t = x) :
    linked N (H.erase s(x,y)) v x ∨ linked N (H.erase s(x,y)) v y := by
  induction p with
  | nil => subst x; exact .inl ⟨.nil,by simp [Uses]⟩
  | @cons a b c adj p ih =>
    by_cases eq : s(a,b) = s(x,y)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact .inl ⟨.nil,by simp [Uses]⟩
      · exact .inr ⟨.nil,by simp [Uses]⟩
    have hab : linked N (H.erase s(x,y)) a b :=
      ⟨.cons adj .nil,by simpa [Uses] using mem_erase.mpr ⟨eq,hu _ (by simp)⟩⟩
    exact (ih (fun e he => hu _ (List.mem_cons_of_mem _ he)) h).imp hab.chain hab.chain

theorem unit_of_minimum (unit : N.UnitTree U) (uv : N.Valid U)
    (hv : N.Valid H) (hc : N.Connected H)
    (hm : ∀ K, N.Valid K → N.Connected K → N.weight H ≤ N.weight K) :
    N.UnitTree H := by
  classical
  refine ⟨hc,?_⟩
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    let J := H.erase s(x,y)
    have vj : N.Valid J := fun _ h => hv _ (mem_of_mem_erase h)
    have split (v : V) : linked N J v x ∨ linked N J v y := by
      obtain ⟨p,hp⟩ := hc v x
      exact sides _ _ p hp rfl
    have join (K : Finset (Sym2 V)) (hi : J ⊆ K) (h : linked N K x y) : N.Connected K := by
      have reach (v : V) : linked N K v y :=
        (split v).elim (fun k => (k.inc hi).chain h) (fun k => k.inc hi)
      exact fun a b => (reach a).chain (reach b).rev
    have wt : N.weight J + N.w s(x,y) = N.weight H := sum_erase_add _ _ he
    have sep : ¬ linked N J x y := by
      intro h
      linarith [hm J vj (join J (Subset.refl _) h), N.pos s(x,y)]
    obtain ⟨a,ha,b,hb,hf⟩ := unit.1.cross {v | linked N J x v} (x := x) (y := y)
      ⟨.nil,by simp [Uses]⟩ sep
    change linked N J x a at ha
    change ¬linked N J x b at hb
    have by' := (split b).resolve_left (fun h => hb h.rev)
    have nf : s(a,b) ∉ J := fun h => hb (ha.chain
      ⟨.cons (N.G.mem_edgeSet.mp (uv _ hf)) .nil,by simpa [Uses] using h⟩)
    let K := insert s(a,b) J
    have hi : J ⊆ K := subset_insert _ _
    have vk : N.Valid K := by
      intro f h
      rcases mem_insert.mp h with rfl|h
      · exact uv _ hf
      exact vj _ h
    have ab : linked N K a b :=
      ⟨.cons (N.G.mem_edgeSet.mp (uv _ hf)) .nil,by simp [Uses,K]⟩
    have hj := hm K vk (join K hi (((ha.inc hi).chain ab).chain (by'.inc hi)))
    have eq : N.weight K = N.w s(a,b) + N.weight J := sum_insert nf
    linarith [unit.2 _ hf]
end LocalError.Network
