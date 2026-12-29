import FixedStretch.Blowup
namespace FixedStretch
open SimpleGraph VFTSpanners Finset
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

noncomputable def dist (G : SimpleGraph V) (w : Sym2 V → ℝ) (D : Fault V)
    (a b : V) : ℝ≥0∞ := faultDistance (G.deleteEdges D.links) w D.nodes a b

def unitW : Sym2 V → ℝ := fun _ => 1

variable [Fintype V] {G H : SimpleGraph V} {m : Mode} {f s : ℕ}

private theorem near {a b : V} {D : Fault V} {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hab : H.Adj a b) (ha : a ∉ D.nodes) (hb : b ∉ D.nodes)
    (he : s(a,b) ∉ D.links) (hw' : w s(a,b) = 1) : dist H w D a b ≤ 1 := by
  have hadj : (H.deleteEdges D.links).Adj a b := by
    rw [← mem_edgeSet,edgeSet_deleteEdges]
    exact ⟨(mem_edgeSet _).mpr hab,he⟩
  unfold dist
  rw [← ENNReal.ofReal_one]
  apply (distance_le_iff_exists_walk _ w hw _ _ _ _ zero_le_one).mpr
  exact ⟨hadj.toWalk,by simp [Avoids,ha,hb],by simp [Adj.toWalk,hw']⟩

omit [Fintype V] [DecidableEq V] in
private theorem length_le {a b : V} {w : Sym2 V → ℝ} (hw : ∀ e, 1 ≤ w e)
    (p : H.Walk a b) : (p.length : ℝ) ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | @cons u v z h p ih =>
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one,walkWeight_cons]
    linarith [hw s(u,v)]

/-- Query separation for both deleting an edge and giving it a large finite weight. -/
private theorem far {a b : V} {D : Fault V} {w : Sym2 V → ℝ}
    (hHG : H ≤ G) (hw : ∀ e, 1 ≤ w e)
    (force : ∀ p : G.Walk a b, p.length ≤ s → Avoids D.nodes p →
      (∀ d ∈ p.edges, d ∉ D.links) → s(a,b) ∈ p.edges)
    (hm : H.Adj a b → (s : ℝ) < w s(a,b)) :
    (s : ℝ≥0∞) < dist H w D a b := by
  by_contra! h
  have hn : ∀ e, 0 ≤ w e := fun e => zero_le_one.trans (hw e)
  have h' : dist H w D a b ≤ ENNReal.ofReal (s : ℝ) := by simpa using h
  obtain ⟨p,hp,hc⟩ := (distance_le_iff_exists_walk _ w hn _ _ _ _ (Nat.cast_nonneg s)).mp h'
  have hl : p.length ≤ s := by exact_mod_cast (length_le hw p).trans hc
  have hg : H.deleteEdges D.links ≤ G := (deleteEdges_le _).trans hHG
  have he := force (p.mapLe hg) (by simpa using hl) (by simpa [Avoids] using hp) (by
    intro d hd
    have hd' := p.edges_subset_edgeSet (show d ∈ p.edges by simpa using hd)
    rw [edgeSet_deleteEdges] at hd'
    exact hd'.2)
  have he' : s(a,b) ∈ p.edges := by simpa using he
  have hed := p.edges_subset_edgeSet he'
  rw [edgeSet_deleteEdges] at hed
  have lower := sublist_weight_le w hn (List.singleton_sublist.mpr he')
  simp only [List.map_singleton,List.sum_singleton] at lower
  exact (not_lt_of_ge (lower.trans hc)) (hm ((mem_edgeSet _).mp hed.1))

def Span (m : Mode) (G H : SimpleGraph V) (s f : ℕ) : Prop :=
  match m with
  | .vertex => VFT G H unitW s f
  | .edge => EFT G H unitW s f

omit [Fintype V] in
theorem span_distance (h : Span m G H s f) (D : Fault V) (hd : Legal G m f D)
    (a b : V) : dist H unitW D a b ≤ (s : ℝ≥0∞) * dist G unitW D a b := by
  cases m with
  | vertex =>
    obtain ⟨hf,he⟩ := hd
    simpa [dist,he] using (show VFT G H unitW s f from h).2 D.nodes hf a b
  | edge =>
    obtain ⟨hn,hf,_⟩ := hd
    simpa [dist,hn] using (show EFT G H unitW s f from h).2 D.links hf a b

theorem Critical.rigid (h : Critical G m f s) (hH : Span m G H s f) : H = G := by
  have sub : H ≤ G := by cases m <;> exact hH.1
  apply le_antisymm sub
  intro a b hab
  obtain ⟨D,hD,ha,hb,he,hp⟩ := h a b hab
  have hnear := near (w := unitW) (fun _ => zero_le_one) hab ha hb he rfl
  have hh := (span_distance hH D hD a b).trans (mul_le_mul_of_nonneg_left hnear (by positivity))
  rw [mul_one] at hh
  by_contra hn
  exact (not_lt_of_ge hh) (far sub (fun _ => le_rfl) hp (fun h => (hn h).elim))

/-- All variable-length binary strings strictly shorter than n bits. -/
def short : ℕ → Finset (List Bool)
  | 0 => ∅
  | n+1 => insert [] (((short n).image (List.cons false)) ∪ ((short n).image (List.cons true)))

theorem short_count (n : ℕ) : (short n).card + 1 = 2^n := by
  induction n with
  | zero => simp [short]
  | succ n ih =>
    have hd : Disjoint ((short n).image (List.cons false)) ((short n).image (List.cons true)) := by
      simp [Finset.disjoint_left]
    rw [short,card_insert_of_notMem (by simp),card_union_of_disjoint hd,
      card_image_of_injective _ (by intro a b h; simpa using h),
      card_image_of_injective _ (by intro a b h; simpa using h),pow_succ]
    omega

theorem mem_short {x : List Bool} {n : ℕ} (h : x.length < n) : x ∈ short n := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases x with
    | nil => simp [short]
    | cons b x =>
      have hx := ih (x := x) (by simp at h; exact h)
      cases b <;> simp [short,hx]

theorem pigeonhole {α : Type*} (S : Finset α) (code : Finset α → List Bool)
    (inj : Set.InjOn code (S.powerset : Set (Finset α))) :
    ∃ T ⊆ S, S.card ≤ (code T).length := by
  by_contra! h
  have hc : S.powerset.image code ⊆ short S.card := by
    intro x hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    exact mem_short (h T (mem_powerset.mp hT))
  have hle := card_le_card hc
  rw [card_image_of_injOn inj,card_powerset] at hle
  have := short_count S.card
  omega

/-- A family indexed by the subsets of the host edges. Every active edge
has cost one. Inactive edges are absent or cost strictly more than s. -/
structure Family (G : SimpleGraph V) (m : Mode) (s f : ℕ) where
  graph : Finset (Sym2 V) → SimpleGraph V
  cost : Finset (Sym2 V) → Sym2 V → ℝ
  sub : ∀ T ⊆ G.edgeFinset, graph T ≤ G
  pos : ∀ T e, 1 ≤ cost T e
  live : ∀ T ⊆ G.edgeFinset, ∀ a b, s(a,b) ∈ T →
    (graph T).Adj a b ∧ cost T s(a,b) = 1
  off : ∀ T ⊆ G.edgeFinset, ∀ a b, s(a,b) ∉ T → (graph T).Adj a b →
    (s : ℝ) < cost T s(a,b)

abbrev Decoder (V : Type*) := List Bool → V → V → Fault V → ℝ≥0∞

def Accurate (A : Family G m s f) (code : Finset (Sym2 V) → List Bool) (read : Decoder V) :=
  ∀ T ⊆ G.edgeFinset, ∀ a b D, Legal G m f D →
    let d := dist (A.graph T) (A.cost T) D a b
    d ≤ read (code T) a b D ∧ read (code T) a b D ≤ (s : ℝ≥0∞) * d

theorem Critical.bits (h : Critical G m f s) (A : Family G m s f)
    (code : Finset (Sym2 V) → List Bool) (read : Decoder V) (ok : Accurate A code read) :
    ∃ T ⊆ G.edgeFinset, G.edgeFinset.card ≤ (code T).length := by
  have sub : ∀ T ⊆ G.edgeFinset, ∀ U ⊆ G.edgeFinset, code T = code U → T ⊆ U := by
    intro T hT U hU he e heT
    induction e with | _ a b =>
      have hab := (mem_edgeSet _).mp (mem_edgeFinset.mp (hT heT))
      obtain ⟨D,hD,ha,hb,he',hp⟩ := h a b hab
      obtain ⟨hadj,hc⟩ := A.live T hT a b heT
      have hnear := near (fun e => zero_le_one.trans (A.pos T e)) hadj ha hb he' hc
      have hle := (ok T hT a b D hD).2.trans (mul_le_mul_of_nonneg_left hnear (by positivity))
      rw [mul_one,he] at hle
      by_contra hn
      exact (not_lt_of_ge ((ok U hU a b D hD).1.trans hle))
        (far (A.sub U hU) (A.pos U) hp (A.off U hU a b hn))
  apply pigeonhole
  intro T hT U hU he
  have ht := mem_powerset.mp hT
  have hu := mem_powerset.mp hU
  exact Subset.antisymm (sub T ht U hu he) (sub U hu T ht he.symm)

def subgraphs (G : SimpleGraph V) (m : Mode) (s f : ℕ) : Family G m s f where
  graph := edgeGraph
  cost := fun _ => unitW
  sub := by
    intro T hT
    apply edgeSet_subset_edgeSet.mp
    intro e he
    exact mem_edgeFinset.mp (hT ((mem_edgeGraph _ _).mp he).1)
  pos := fun _ _ => le_rfl
  live := by
    intro T hT a b he
    exact ⟨(mem_edgeSet _).mp ((mem_edgeGraph _ _).mpr
      ⟨he,G.not_isDiag_of_mem_edgeFinset (hT he)⟩),rfl⟩
  off := by
    intro T _ a b he hadj
    exact (he ((mem_edgeGraph _ _).mp ((mem_edgeSet _).mpr hadj)).1).elim

noncomputable def binary (G : SimpleGraph V) (m : Mode) (s f : ℕ) : Family G m s f where
  graph := fun _ => G
  cost := fun T e => if e ∈ T then 1 else (s : ℝ)+1
  sub := fun _ _ => le_rfl
  pos := by intro T e; split <;> simp
  live := by
    intro T hT a b he
    exact ⟨(mem_edgeSet _).mp (mem_edgeFinset.mp (hT he)),by simp [he]⟩
  off := by intro T _ a b he _; simp [he]

/-- The unweighted host-label convention of Appendix C.3. For vertex faults
this is exactly the input-legal convention too. -/
def SubgraphBound (G : SimpleGraph V) (m : Mode) (s f : ℕ) : Prop :=
  ∀ (encode : SimpleGraph V → List Bool) (read : Decoder V),
    (∀ H ≤ G, ∀ a b D, Legal G m f D →
      dist H unitW D a b ≤ read (encode H) a b D ∧
      read (encode H) a b D ≤ (s : ℝ≥0∞)*dist H unitW D a b) →
    ∃ H ≤ G, G.edgeFinset.card ≤ (encode H).length

theorem Critical.subgraph_bound (h : Critical G m f s) : SubgraphBound G m s f := by
  intro encode read ok
  let A := subgraphs G m s f
  obtain ⟨T,hT,hlen⟩ := h.bits A (fun T => encode (A.graph T)) read
    (fun T hT => ok _ (A.sub T hT))
  exact ⟨_,A.sub T hT,hlen⟩

/-- For edge queries restricted to input edges, keep the underlying graph
fixed. Two possible weights per edge suffice. -/
def BinaryBound (G : SimpleGraph V) (m : Mode) (s f : ℕ) : Prop :=
  ∀ (encode : (Sym2 V → ℝ) → List Bool) (read : Decoder V),
    (∀ w : Sym2 V → ℝ, (∀ e, w e = 1 ∨ w e = (s : ℝ)+1) →
      ∀ a b D, Legal G m f D → dist G w D a b ≤ read (encode w) a b D ∧
      read (encode w) a b D ≤ (s : ℝ≥0∞)*dist G w D a b) →
    ∃ w : Sym2 V → ℝ, (∀ e, w e = 1 ∨ w e = (s : ℝ)+1) ∧
      G.edgeFinset.card ≤ (encode w).length

theorem Critical.binary_bound (h : Critical G m f s) : BinaryBound G m s f := by
  intro encode read ok
  let A := binary G m s f
  have hw : ∀ T e, A.cost T e = 1 ∨ A.cost T e = (s : ℝ)+1 := by
    intro T e
    simp only [A,binary]
    split <;> simp
  obtain ⟨T,_,hlen⟩ := h.bits A (fun T => encode (A.cost T)) read
    (fun T _ => ok _ (hw T))
  exact ⟨_,hw T,hlen⟩

end FixedStretch
