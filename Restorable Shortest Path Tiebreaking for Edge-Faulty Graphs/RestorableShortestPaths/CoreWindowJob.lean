import RestorableShortestPaths.CoreWindowDepth

/-!
# Inputs and coverage region of a truncated job

Each entry in the short list of cuts consists of an omitted edge e and
the remaining failures K. All entries describe the same graph after e
is deleted. The active set is determined from stored records for the
lower-fault graphs. The proof uses the selected full routes to describe
coverage, but they are absent from the local program.
-/

namespace RestorableShortestPaths.Distributed.Truncated

universe u

structure Cut (V : Type u) where
  edge : Arc V
  lower : Route V
  deriving DecidableEq

def Cut.full {V : Type u} (c : Cut V) := c.edge :: c.lower

structure Key (V : Type u) where
  first : Cut V
  rest : List (Cut V)
  deriving DecidableEq

namespace Key

variable {V : Type u} {G : Graph V} {ρ : Family V} {J : Key V}
    {s t x y : V} {f L B : Nat} {c : Cut V}

def cuts (J : Key V) := J.first :: J.rest
def full (J : Key V) := J.first.full

theorem first_mem (J : Key V) : J.first ∈ J.cuts := List.mem_cons_self

def Legal (J : Key V) (G : Graph V) (f : Nat) : Prop :=
  ∀ c ∈ J.cuts, Valid G c.full ∧ c.full.length ≤ f ∧ G.without c.full = G.without J.full

theorem Legal.valid (h : J.Legal G f) : Valid G J.full := (h _ J.first_mem).1

theorem Legal.length (h : J.Legal G f) : J.full.length ≤ f := (h _ J.first_mem).2.1

theorem Legal.lower (h : J.Legal G f) (hc : c ∈ J.cuts) :
    Valid G c.lower ∧ c.lower.length < f ∧
      Subgraph (G.without J.full) (G.without c.lower) := by
  obtain ⟨hv,hl,he⟩ := h c hc
  refine ⟨hv.tail,hl,?_⟩
  rw [← he]
  exact fun ha => ha.1

theorem Legal.sub (h : J.Legal G f) (hc : c ∈ J.cuts) :
    Subgraph (G.without J.full) (G.without c.lower) :=
  (h.lower hc).2.2

theorem Legal.chosen (h : J.Legal G f) (hc : c ∈ J.cuts) (hr : RPTS G f ρ)
    (hj : Reach (G.without J.full) s t) :
    Shortest (G.without c.lower) s t (ρ c.lower s t) :=
  (hr c.lower (h.lower hc).1 (h.lower hc).2.1.le).hit (hj.mono (h.sub hc))

structure Eligible (J : Key V) (G : Graph V) (ρ : Family V) (s t : V) (L B : Nat) : Prop where
  joined : Reach (G.without J.full) s t
  near : ∀ c ∈ J.cuts, Window L (ρ c.lower s t) c.edge
  cap : (ρ J.full s t).length ≤ (ρ [] s t).length + B

def Region (J : Key V) (G : Graph V) (ρ : Family V) (s : V) (L B : Nat) (x : V) : Prop :=
  Reach (G.without J.full) s x ∧ ∃ t, J.Eligible G ρ s t L B ∧
    ∃ q, Walk (G.without J.full) x t q ∧ ρ J.full s t = ρ J.full s x ++ q

theorem Eligible.region (h : J.Eligible G ρ s t L B) : J.Region G ρ s L B t :=
  ⟨h.joined,t,h,[],.nil t,(List.append_nil _).symm⟩

theorem Region.prefix_cap (hx : J.Region G ρ s L B x) (hr : RPTS G f ρ) :
    (ρ J.full s x).length ≤ (ρ [] s x).length + B := by
  obtain ⟨hj,t,ht,q,hq,he⟩ := hx
  have hb := hr [] (by simp [Valid]) (Nat.zero_le _)
  have hxt := ((hb.hit (hj.mono (G.without_sub _))).walk.append (hq.mono (G.without_sub _)))
  have hl := (hb.hit hxt.reach).min _ hxt
  rw [List.length_append] at hl
  have hu := ht.cap
  rw [he,List.length_append] at hu
  omega

theorem Region.lower_cap (hx : J.Region G ρ s L B x) (h : J.Legal G f)
    (hr : RPTS G f ρ) (hc : c ∈ J.cuts) :
    (ρ c.lower s x).length ≤ (ρ [] s x).length + B := by
  have hw := ((hr _ h.valid h.length).hit hx.1).walk
  exact ((h.chosen hc hr hx.1).min _ (hw.mono (h.sub hc))).trans (hx.prefix_cap hr)

/-- For a prefix vertex, every relevant edge is near in *any* lower
graph in which the witnessing route survives, including the base graph. -/
theorem Region.window (hx : J.Region G ρ s L B x) (h : J.Legal G f)
    (hr : RPTS G f ρ) (hc : c ∈ J.cuts) {K : Route V}
    (hv : Valid G K) (hk : K.length ≤ f)
    (h₁ : Subgraph (G.without c.lower) (G.without K))
    (ha : ¬ Avoids (ρ K s x) c.edge) : Window (L+B+1) (ρ K s x) c.edge := by
  obtain ⟨hj,t,ht,q,_,he⟩ := hx
  have h₂ : Subgraph (G.without J.full) (G.without K) := h₁.trans (h.sub hc)
  have h₃ := hr _ hv hk
  have hp := h₃.hit (hj.mono h₂)
  have ht' := h₃.hit (ht.joined.mono h₂)
  apply (ht.near c hc).transfer ((h.chosen hc hr ht.joined).walk.mono h₁) ht' hp.walk _ ha
  have hl := hp.min _ (((hr _ h.valid h.length).hit hj).walk.mono h₂)
  have hu := ht.cap
  have hbase := (hr [] (by simp [Valid]) (Nat.zero_le _)).hit
    (ht.joined.mono (G.without_sub _))
  have hh := hbase.min _ (ht'.walk.mono (G.without_sub _))
  rw [he,List.length_append] at hu
  omega

theorem Region.time (hx : J.Region G ρ s L B x) (h : J.Legal G f)
    (hr : RPTS G f ρ) (hc : c ∈ J.cuts)
    (ha : ¬ Avoids (ρ c.lower s x) c.edge)
    {d : Nat} (hd : Depth (G.without c.lower) s c.edge d) :
    d ≤ (ρ J.full s x).length ∧ (ρ J.full s x).length ≤ d + (L+B) := by
  have hp := h.chosen hc hr hx.1
  obtain ⟨d',hd',hl,_⟩ := (hx.window h hr hc (h.lower hc).1
    (h.lower hc).2.1.le (fun ha => ha) ha).depth hp
  obtain rfl := hd.unique hd'
  have hu := hp.min _ (((hr _ h.valid h.length).hit hx.1).walk.mono (h.sub hc))
  refine ⟨hl.trans hu,?_⟩
  obtain ⟨_,t,ht,q,_,he⟩ := hx
  have ht' := h.chosen hc hr ht.joined
  obtain ⟨_,hdt,_,hlt⟩ := (ht.near c hc).depth ht'
  have := hd.unique hdt
  have hh := (hr [] (by simp [Valid]) (Nat.zero_le _)).hit
    (ht.joined.mono (G.without_sub _))
  have hle := hh.min _ (ht'.walk.mono (G.without_sub _))
  have hcap := ht.cap
  rw [he,List.length_append] at hcap
  omega

end Key

end RestorableShortestPaths.Distributed.Truncated
