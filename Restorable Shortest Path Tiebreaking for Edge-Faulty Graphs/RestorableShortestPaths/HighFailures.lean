import RestorableShortestPaths.LongFailures

/-! # Choosing the common graph for the long-detour bound

A high baseline vertex has ordinary distance at least L to the target.
Delete edges with two high baseline endpoints. Every baseline fault
outside the last L arcs disappears in this common graph. The last L²
arcs, if present and surviving in that graph, are an optimal terminal
segment there. Both failed undirected arcs may be presented either way.
-/

namespace RestorableShortestPaths.InternalFaults.Long

variable {V W : Type*} {G : Graph V} {S : Finset V} {ρ : Family V} {π : Scheme V}
    {s t u : V} {L : Nat} {e : Arc V} {F : Route V}

def high (G : Graph V) (π : Scheme V) (S : Finset V) (t : V) (L : Nat) (v : V) : Prop :=
  baseline π S t v ∧ ∀ p, Walk G v t p → L ≤ p.length

def common (G : Graph V) (π : Scheme V) (S : Finset V) (t : V) (L : Nat) :=
  trimmed G (high G π S t L)

theorem far_endpoints (hπ : Tiebreaking G π) (hs : s ∈ S) (he : e ∈ π s t)
    (hfar : e ∉ lastArcs L (π s t)) : inside (high G π S t L) [e] := by
  have hr : Reach G s t := by
    by_contra h;simp [hπ.miss h] at he
  obtain ⟨x,y⟩ := e
  have hb := inside_one hπ hs he _ List.mem_cons_self
  have hp := hπ.hit hr
  obtain ⟨l,r,eq,hl,ha,hw⟩ := hp.walk.cutArc he
  have hd : L ≤ r.length := by
    by_contra! h
    apply hfar
    rw [eq,lastArcs,List.drop_append_of_le_length (by simp only [List.length_append,List.length_cons];omega)]
    exact List.mem_append_right _ List.mem_cons_self
  rw [eq] at hp
  have hx := hp.right hl (.cons ha hw)
  have hy := hx.right (Walk.single ha) hw
  intro a ah
  obtain rfl := List.mem_singleton.mp ah
  exact ⟨⟨hb.1,fun q hq => hd.trans ((Nat.le_succ _).trans (hx.min _ hq))⟩,
    ⟨hb.2,fun q hq => hd.trans (hy.min _ hq)⟩⟩

variable [Lean.Grind.AddCommMonoid W] [LE W] [Std.IsPreorder W] [Lean.Grind.OrderedAdd W]
    {w : Arc V → W}

/-- This predicate is intrinsic to the input graph and the selected
one-fault path. There is no counting or convergence premise. -/
def LongTail (G : Graph V) (ρ : Family V) (S : Finset V) (t s : V) (e : Arc V) (L : Nat) :=
  let p := ρ [e] s t
  L*L ≤ p.length ∧ ∀ a ∈ lastArcs (L*L) p, (common G (ρ []) S t L).adj a.1 a.2

theorem segment_of_tail (hπ : Tiebreaking G (ρ [])) (hs : s ∈ S) (he : e ∈ ρ [] s t)
    (hfar : e ∉ lastArcs L (ρ [] s t)) (hlong : LongTail G ρ S t s e L)
    (hp : Opt (G.without [e]) w s t (ρ [e] s t)) :
    ∃ z : Segment (common G (ρ []) S t L) ρ w S t L, z.s=s ∧ z.e=e := by
  let p := ρ [e] s t
  let q := lastArcs (L*L) p
  let a := p.take (p.length-L*L)
  have eq : p = a++q := (List.take_append_drop ..).symm
  change Opt (G.without [e]) w s t p at hp
  rw [eq] at hp
  obtain ⟨v,ha,hq⟩ := hp.shortest.walk.split
  have hJ : Walk (common G (ρ []) S t L) v t q := hq.transfer hlong.2
  have opt := restrict (hp.right ha hq) (sub (far_endpoints hπ hs he hfar)) hJ
  have length : L*L ≤ q.length := by
    have h := hlong.1
    change L*L ≤ p.length at h
    unfold q lastArcs
    rw [List.length_drop]
    omega
  exact ⟨⟨s,hs,e,he,v,a,q,eq,opt,length⟩,rfl,rfl⟩

variable [Fintype V] [DecidableEq V]

theorem long_pairs (hπ : Tiebreaking G (ρ []))
    (hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Generated (G.without [b]) w (ρ [b])) (hL : 0<L) :
    ∃ A : Finset V, L*A.card ≤ 3*Fintype.card V+2*S.card*L^2 ∧ (∀ x ∈ A, G.adj x t) ∧
      ∀ s ∈ S, ∀ e ∈ ρ [] s t, e ∉ lastArcs L (ρ [] s t) →
        LongTail G ρ S t s e L → ∀ f ∈ ρ [e] s t, ∀ F,
          G.without F = G.without [e,f] → Serves G A s t F := by
  let J := common G (ρ []) S t L
  obtain ⟨A,ha,hg,good⟩ := cover (J := J) (w := w) hπ
    (fun a hs b he => (hr a hs b he).scheme) hL
  refine ⟨A,ha,hg,?_⟩
  intro s hs e he hfar hlong f hf F hF
  have hgen := hr s hs e he
  have hj : Reach (G.without [e]) s t := by
    by_contra h;simp [hgen.miss h] at hf
  obtain ⟨z,zs,ze⟩ := segment_of_tail hπ hs he hfar hlong (hgen.hit hj)
  have h₁ := inside_one hπ hs he _ List.mem_cons_self
  have h₂ := endpoints hgen.scheme hf
  have kept (v : V) (hv : v ∈ vertices t (ρ [e] s t)) : covered J ρ w S t L v :=
    Or.inr ⟨z,by simpa only [zs,ze] using hv⟩
  have ho := good s hs [e,f] (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨Or.inl h₁.1,Or.inl h₁.2⟩
    · exact ⟨kept _ h₂.1,kept _ h₂.2⟩)
  unfold Serves at ho ⊢
  rwa [hF]

end RestorableShortestPaths.InternalFaults.Long

