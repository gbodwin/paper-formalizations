import UniqueShortestPaths.Decomposition

/-! A witness graph admits arbitrary real weights. Competitors may repeat vertices.
At a simple system, dropping loops never removes a prescribed path.
-/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {V I : Type*}

def Path.Proper : Path V → Prop
  | .last _ => True
  | .step a p => a ≠ p.source ∧ p.Proper

theorem Path.simple_proper {p : Path V} (h : p.Simple) : p.Proper := by
  induction p with
  | last => trivial
  | step a p ih =>
    obtain ⟨ha,hp⟩ := List.nodup_cons.mp h
    exact ⟨fun he => ha (he.symm ▸ p.source_mem), ih hp⟩

def Path.Walk (p : Path V) (E : Set (Arc V)) :=
  p.Proper ∧ ∀ e, 0 < p.flow e → e ∈ E

def used (P : I → Path V) : Set (Arc V) := {e | ∃ i, 0 < (P i).flow e}

theorem Path.source_of_flow {p : Path V} {e : Arc V} (he : 0 < p.flow e) :
    e.val.1 ∈ p.nodes := by
  induction p with
  | last => simp [flow] at he
  | step a p ih =>
    by_cases h : e.val = (a,p.source)
    · simp [nodes,h]
    exact List.mem_cons.mpr (.inr (ih (by simpa [flow,edge_apply,h] using he)))

/-- Replace the last vertex of p by q, with matching endpoints. -/
def Path.join (q : Path V) : Path V → Path V
  | .last _ => q
  | .step a p => .step a (q.join p)

theorem Path.join_spec {p q : Path V} (hp : p.Proper) (hq : q.Proper)
    (he : p.target = q.source) :
    (q.join p).source = p.source ∧ (q.join p).target = q.target ∧
    (q.join p).Proper ∧ (q.join p).flow = p.flow + q.flow ∧
    (q.join p).nodes.length + 1 = p.nodes.length + q.nodes.length := by
  induction p with
  | last a => simp [join, source, hq, flow, nodes, Nat.add_comm, show a = q.source from he]
  | step a p ih =>
    obtain ⟨hs,ht,hv,hf,hl⟩ := ih hp.2 he
    refine ⟨rfl, ht, ⟨by rw [hs]; exact hp.1,hv⟩, ?_, ?_⟩
    · simp [join, flow, hs,hf,add_assoc]
    · simp only [join,nodes,List.length_cons]
      omega

theorem Path.detour {p c : Path V} (hp : p.Proper) (hc : c.Proper)
    (he : c.target = c.source) (hn : 1 < c.nodes.length) (hx : c.source ∈ p.nodes) :
    ∃ q : Path V, q.source = p.source ∧ q.target = p.target ∧ q.Proper ∧
      q.flow = p.flow + c.flow ∧ p.nodes.length < q.nodes.length := by
  induction p with
  | last a =>
    have h : c.source = a := by simpa [nodes] using hx
    exact ⟨c,h,he.trans h,hc,by simp [flow],hn⟩
  | step a p ih =>
    rcases List.mem_cons.mp hx with h|h
    · obtain ⟨hs,ht,hv,hf,hl⟩ := join_spec hc hp (he.trans h)
      exact ⟨_,hs.trans h,ht,hv,hf.trans (add_comm _ _),by omega⟩
    obtain ⟨q,hs,ht,hv,hf,hl⟩ := ih hp.2 h
    refine ⟨.step a q,rfl,ht,⟨by rw [hs]; exact hp.1,hv⟩,?_,?_⟩
    · simp [flow,hs,hf,add_assoc]
    · simpa [nodes] using hl

variable [Fintype V]

def Realizes (P : I → Path V) (E : Set (Arc V)) (w : Vector V) : Prop :=
  ∀ i, (P i).Walk E ∧ ∀ q : Path V, q.Walk E → q.source = (P i).source →
    q.target = (P i).target → q ≠ P i → (P i).cost w < q.cost w

def Strong (P : I → Path V) := ∃ E w, Realizes P E w

theorem Realizes.subset {P : I → Path V} {E : Set (Arc V)} {w : Vector V}
    (h : Realizes P E w) : used P ⊆ E := by
  rintro e ⟨i,hi⟩
  exact (h i).1.2 e hi

/-- The extra-lap argument of Fact 2.1 on the graph of used arcs. -/
theorem Realizes.cycle_pos {P : I → Path V} {E : Set (Arc V)} {w : Vector V}
    (h : Realizes P E w) {c : Path V} (hc : c.Walk (used P))
    (he : c.target = c.source) (hn : 1 < c.nodes.length) : 0 < c.flow ⬝ᵥ w := by
  have hx : ∃ i, c.source ∈ (P i).nodes := by
    cases c with
    | last a => simp [Path.nodes] at hn
    | step a p =>
      let e : Arc V := ⟨(a,p.source),hc.1.1⟩
      have hpos : 0 < (Path.step a p).flow e := by
        exact add_pos_of_pos_of_nonneg (by simp [edge_apply, e]) (p.nonneg e)
      obtain ⟨i,hi⟩ := hc.2 e hpos
      exact ⟨i,Path.source_of_flow hi⟩
  obtain ⟨i,hi⟩ := hx
  obtain ⟨q,hs,ht,hq,hf,hl⟩ := Path.detour (h i).1.1 hc.1 he hn hi
  have hwalk : q.Walk E := by
    refine ⟨hq,fun e he' => ?_⟩
    rw [hf, Pi.add_apply] at he'
    by_cases hh : 0 < (P i).flow e
    · exact (h i).1.2 e hh
    exact h.subset (hc.2 e (by linarith))
  have hlt := (h i).2 q hwalk hs ht (by rintro rfl; exact lt_irrefl _ hl)
  rw [Path.cost_flow, Path.cost_flow, hf, add_dotProduct] at hlt
  linarith only [hlt]

end UniqueShortestPaths
