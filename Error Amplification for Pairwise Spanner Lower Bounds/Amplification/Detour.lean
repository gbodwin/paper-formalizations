import Amplification.Projection
open SimpleGraph Finset
namespace Amplification
variable {W V : Type*} {G : SimpleGraph V} {k : ℕ}

def Requires (G : SimpleGraph V) (u v : V) (e : Sym2 V) : Prop :=
  G.Reachable u v ∧ ∀ w : G.Walk u v, w.length = G.dist u v → e ∈ w.edges

def TwoColor (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 2, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

lemma parity {c : V → Fin 2} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    {s t : V} (w : G.Walk s t) : (w.length + (c s).val) % 2 = (c t).val := by
  induction w with
  | nil => simp; omega
  | cons e p ih =>
    have h := hc e
    rw [Walk.length_cons]
    omega

lemma gap (hg : TwoColor G) {u v : V} (w : G.Walk u v)
    (h : w.length < G.dist u v + 2) : w.length = G.dist u v := by
  obtain ⟨p,hp⟩ := w.reachable.exists_walk_length_eq_dist
  obtain ⟨c,hc⟩ := hg
  have := parity hc w
  have h' := parity hc p
  have := dist_le w
  omega

lemma mapLe_edges {R : SimpleGraph V} (h : R ≤ G) {u v : V} (p : R.Walk u v) :
    (p.mapLe h).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (Walk.cons (h e) (p.mapLe h)).edges = _
    rw [Walk.edges_cons, ih, Walk.edges_cons]

namespace Layout
variable {D : Layout W V k} {H : SimpleGraph W} {s t : W}

noncomputable def cost (D : Layout W V k) (G : SimpleGraph V) (s t : W) :=
  ∑ i, G.dist (D.x s i) (D.x t i)

def CopyAt (D : Layout W V k) (s t : W) (F : Fin k → V → W) :=
  ∀ i a, D.Fiber s t i a → F i (D.x a i) = a

lemma shortTrace (h : ∀ a b, H.Adj a b → D.Step (fun _ => G) a b)
    (w : H.Walk s t) (hs : D.level s + w.length < D.level t + D.cost G s t + 2*k)
    {F : Fin k → V → W} (hf : D.CopyAt s t F) :
    D.Trace (fun i => G ⊓ SimpleGraph.comap (F i) H) s t w.length := by
  refine traceWithin (s := s) (N := w.length) ?_ w .nil (by simp)
  intro a b e hw
  rcases h a b e with tr|⟨i,ha,hb,hx,he⟩
  · exact .inl tr
  obtain ⟨u,v⟩ := forced_fiber h i ha hb hx he hs hw
  refine .inr ⟨i,ha,hb,hx,he,?_⟩
  rw [comap_adj,hf i a u,hf i b v]
  exact e

lemma required_survives {F : V → W} {u v : V}
    (p : (G ⊓ SimpleGraph.comap F H).Walk u v)
    (hp : p.length = G.dist u v) {e : Sym2 V} (he : Requires G u v e) :
    Sym2.map F e ∈ H.edgeSet := by
  have hm := he.2 (p.mapLe inf_le_left) (by rw [Walk.length_mapLe,hp])
  rw [mapLe_edges] at hm
  exact (show e ∈ (G ⊓ SimpleGraph.comap F H).edgeSet → Sym2.map F e ∈ H.edgeSet from
    Sym2.inductionOn e (fun x y h => show H.Adj (F x) (F y) from
      ((inf_adj _ _ x y).mp h).2)) (p.edges_subset_edgeSet hm)

/-- Contrapositive form of Lemma 2.5. At least one layer keeps every required edge. -/
theorem detour (h : ∀ a b, H.Adj a b → D.Step (fun _ => G) a b)
    (hg : TwoColor G) (w : H.Walk s t)
    (hs : D.level s + w.length < D.level t + D.cost G s t + 2*k)
    {F : Fin k → V → W} (hf : D.CopyAt s t F) :
    ∃ i, ∀ e, Requires G (D.x s i) (D.x t i) e → Sym2.map (F i) e ∈ H.edgeSet := by
  obtain ⟨f,hf',hb,_⟩ := shortTrace h w hs hf
  have sm : ∃ i, f i < G.dist (D.x s i) (D.x t i) + 2 := by
    by_contra! bad
    have b := sum_le_sum (s := univ) (fun i _ => bad i)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
    unfold cost at hs
    omega
  obtain ⟨i,hi⟩ := sm
  obtain ⟨p,hp⟩ := hf' i
  have g := gap hg (p.mapLe inf_le_left) (by rw [Walk.length_mapLe,hp]; exact hi)
  rw [Walk.length_mapLe] at g
  exact ⟨i,fun _ he => required_survives p g he⟩

/-- The shortest case needs no parity assumption. All layers retain a shortest walk. -/
theorem tight (h : ∀ a b, H.Adj a b → D.Step (fun _ => G) a b)
    (w : H.Walk s t) (hs : D.level s + w.length ≤ D.level t + D.cost G s t)
    {F : Fin k → V → W} (hf : D.CopyAt s t F) (i : Fin k) :
    ∃ p : (G ⊓ SimpleGraph.comap (F i) H).Walk (D.x s i) (D.x t i),
      p.length = G.dist (D.x s i) (D.x t i) := by
  obtain ⟨f,hf',hb,_⟩ := shortTrace h w (by have := i.isLt; omega) hf
  have lo (j) : G.dist (D.x s j) (D.x t j) ≤ f j := by
    obtain ⟨p,hp⟩ := hf' j
    simpa only [Walk.length_mapLe,hp] using dist_le (p.mapLe inf_le_left)
  obtain ⟨p,hp⟩ := hf' i
  refine ⟨p, hp.trans (le_antisymm ?_ (lo i))⟩
  by_contra! bad
  have hi := sum_lt_sum (s := univ) (fun j _ => lo j) ⟨i,mem_univ _,bad⟩
  unfold cost at hs
  omega
end Layout
end Amplification
