import RestorableShortestPaths.AppendixCounts
import RestorableShortestPaths.CoreOverlay

/-! Finite support and graph transport for Appendix B. These lemmas were
first written as independent consumer tests of e267698, and are now included
in the project for the full lower-bound construction. -/
namespace RestorableShortestPaths.AppendixTree.Comb
open RestorableShortestPaths AppendixTree
variable {ds : List Nat}

def support (ds : List Nat) := (nodes ds).image List.reverse

def restricted (ds : List Nat) : Graph Node where
  adj x y := tree.adj x y ∧ x ∈ support ds ∧ y ∈ support ds
  symm h := ⟨tree.symm h.1,h.2.2,h.2.1⟩
  loopless h := tree.loopless h.1

theorem count (ds : List Nat) : (support ds).card = (nodes ds).card :=
  Finset.card_image_of_injective _ List.reverse_injective

theorem supported {w : Node} (p : Leaf ds) (hp : w.reverse <+: p.word) : w ∈ support ds :=
  Finset.mem_image.mpr ⟨w.reverse,mem_of_prefix p hp,List.reverse_reverse w⟩

theorem upward (p : Leaf ds) (w : Node) (h : w.reverse <+: p.word) :
    Walk (restricted ds) w [] (toRoot w) := by
  induction w with
  | nil => exact .nil _
  | cons b w ih =>
    have hp : w.reverse <+: p.word := (List.prefix_append w.reverse [b]).trans (by simpa only [List.reverse_cons] using h)
    exact .cons ⟨Or.inr ⟨b,rfl⟩,supported p h,supported p hp⟩ (ih hp)

theorem route (p : Leaf ds) : Walk (restricted ds) [] p.word.reverse p.path :=
  (upward p p.word.reverse (by simp)).reverse

theorem label_edges (p : Leaf ds) : Valid (restricted ds) p.faults := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨q,hq⟩ := label_realized p a ha
  have h := (uses (labels_nonempty p _ ha) q.word).mpr hq
  have hw := upward q q.word.reverse (by simp)
  rcases not_avoids.mp h with h|h
  · exact hw.mem_adj h
  · exact (restricted ds).symm (hw.mem_adj h)

theorem sub (ds : List Nat) : Subgraph (restricted ds) tree := fun h => h.1

theorem unique (p : Leaf ds) {P : Route Node} (hw : Walk (restricted ds) [] p.word.reverse P)
    (hs : Simple p.word.reverse P) : P = p.path := from_root_unique (hw.mono (sub ds)) hs

theorem shortest (p : Leaf ds) : Shortest (restricted ds) [] p.word.reverse p.path := by
  obtain ⟨P,hP⟩ := (route p).reach.shortest
  exact (unique p hP.walk hP.simple) ▸ hP

theorem lex_union (q : Leaf ds) (L : List (Leaf ds)) :
    Walk ((restricted ds).without (L.flatMap Leaf.faults)) [] q.word.reverse q.path ↔
      ∀ p ∈ L, ¬ p.before q := by
  constructor
  · intro hw p hp hb
    obtain ⟨e,he,hbad⟩ := (physical_cut p q).mpr hb
    apply hbad
    have hs : Subgraph ((restricted ds).without (L.flatMap Leaf.faults)) ((restricted ds).delete e) := by
      intro x y ha
      obtain ⟨hadj,havoid⟩ := (Graph.without_adj _).mp ha
      exact ⟨hadj,havoid e (List.mem_flatMap.mpr ⟨p,hp,he⟩)⟩
    exact (hw.mono hs).of_delete.2
  · intro h
    apply (route q).transfer
    intro a ha
    rw [Graph.without_adj]
    refine ⟨(route q).mem_adj ha,?_⟩
    intro e he hbad
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
    apply h p hp
    apply (physical_cut p q).mp
    refine ⟨e,he,?_⟩
    apply not_avoids.mpr
    change SameEdge e a at hbad
    rcases hbad with eq|eq
    · exact Or.inl (eq ▸ ha)
    · exact Or.inr (eq ▸ ha)

theorem lex_reachable (q : Leaf ds) (L : List (Leaf ds)) :
    Reach ((restricted ds).without (L.flatMap Leaf.faults)) [] q.word.reverse ↔
      ∀ p ∈ L, ¬ p.before q := by
  rw [← lex_union]
  refine ⟨?_,Walk.reach⟩
  intro h
  obtain ⟨P,hP⟩ := h.shortest
  have he := unique q (hP.walk.mono ((restricted ds).without_sub _)) hP.simple
  exact he ▸ hP.walk

theorem words_distinct : Function.Injective (@Leaf.word ds) := by
  intro p
  induction p with
  | stop => intro q; cases q; exact fun _ => rfl
  | @branch d ds i p ih =>
    intro q he
    cases q with
    | branch j q =>
      have h := List.append_inj he ((block_length i).trans (block_length j).symm)
      obtain rfl := block_injective h.1
      obtain rfl := ih h.2
      rfl

theorem counts {t : Nat} (ht : 2 ≤ t) (f : Nat) :
    let ds := widths t (f+1)
    let d := t^(2^f)
    (support ds).card ≤ 2*(f+1)*d^2 ∧
    ((terminals ds).image List.reverse).card = t^(2^(f+1)-1) ∧
    ∀ p : Leaf ds, distance (restricted ds) [] p.word.reverse = some ds.sum ∧
      ds.sum ≤ 2*d ∧ Valid (restricted ds) p.faults ∧ p.faults.length ≤ f+1 := by
  intro D d
  obtain ⟨_,hb,hc⟩ := observation1_power_parameters ht f
  refine ⟨(count _).trans_le hc,(Finset.card_image_of_injective _ List.reverse_injective).trans hb,?_⟩
  intro p
  refine ⟨by rw [(shortest p).distance,uniform_path_length],widths_depth ht f,label_edges p,?_⟩
  exact (actual_fault_budget p).trans_eq (widths_length _ _)


abbrev Vertex (ds : List Nat) := {x : Node // x ∈ support ds}
def finite (ds : List Nat) : Graph (Vertex ds) where
  adj x y := tree.adj x.val y.val
  symm h := tree.symm h
  loopless h := tree.loopless h

def bound (p : Leaf ds) (x : Node) : Vertex ds :=
  if h : x ∈ support ds then ⟨x,h⟩ else ⟨[],supported p (by simp)⟩
theorem forget_bound (p : Leaf ds) {x : Node} (hx : x ∈ support ds) :
    (bound p x).val = x := by simp [bound,hx]

def promote (p : Leaf ds) (e : Arc Node) := (bound p e.1,bound p e.2)
def forget (e : Arc (Vertex ds)) : Arc Node := (e.1.val,e.2.val)

theorem lift_walk (p : Leaf ds) {x y : Node} {r : Route Node} {F : Route Node}
    (hv : Valid (restricted ds) F) (hw : Walk ((restricted ds).without F) x y r) :
    Walk ((finite ds).without (F.map (promote p))) (bound p x) (bound p y) (r.map (promote p)) := by
  induction hw with
  | nil => exact .nil _
  | @cons x y z u he _ ih =>
    obtain ⟨⟨hxy,hx,hy⟩,ha⟩ := (Graph.without_adj _).mp he
    refine .cons ((Graph.without_adj _).mpr ⟨?_,?_⟩) ih
    · change tree.adj (bound p x).val (bound p y).val
      rw [forget_bound p hx,forget_bound p hy]
      exact hxy
    · intro e he hbad
      obtain ⟨⟨i,j⟩,hm,rfl⟩ := List.mem_map.mp he
      have ⟨_,hi,hj⟩ := hv _ hm
      apply ha _ hm
      rcases hbad with h|h
      · left
        simpa only [forget,promote,forget_bound p hx,forget_bound p hy,
          forget_bound p hi,forget_bound p hj] using congrArg forget h
      · right
        simpa only [forget,promote,Prod.swap,forget_bound p hx,forget_bound p hy,
          forget_bound p hi,forget_bound p hj] using congrArg forget h

theorem forget_walk (p : Leaf ds) {x y : Vertex ds} {r : Route (Vertex ds)} {F : Route Node}
    (hw : Walk ((finite ds).without (F.map (promote p))) x y r) :
    Walk ((restricted ds).without F) x.val y.val (r.map forget) := by
  induction hw with
  | nil => exact .nil _
  | @cons x y z u he _ ih =>
    obtain ⟨hxy,ha⟩ := (Graph.without_adj _).mp he
    refine .cons ((Graph.without_adj _).mpr ⟨⟨hxy,x.property,y.property⟩,?_⟩) ih
    intro e hm hbad
    apply ha _ (List.mem_map_of_mem hm)
    have hb (v : Vertex ds) : bound p v.val = v := Subtype.ext (forget_bound p v.property)
    rcases hbad with h|h
    · subst e
      left
      simp [promote,hb]
    · have he : e = (y.val,x.val) := by simpa using (congrArg Prod.swap h).symm
      subst e
      right
      simp [promote,hb]

theorem physical_finite (q : Leaf ds) (L : List (Leaf ds)) :
    let F := L.flatMap Leaf.faults
    Fintype.card (Vertex ds) = (nodes ds).card ∧
    Valid (finite ds) (F.map (promote q)) ∧
    (Reach ((finite ds).without (F.map (promote q))) (bound q []) (bound q q.word.reverse) ↔
      ∀ p ∈ L, ¬ p.before q) := by
  intro F
  have hv : Valid (restricted ds) F := by
    intro e he
    obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp he
    exact label_edges p _ hm
  refine ⟨(Fintype.card_coe _).trans (count ds),?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨hadj,hx,hy⟩ := hv _ ha
    change tree.adj (bound q a.1).val (bound q a.2).val
    rwa [forget_bound q hx,forget_bound q hy]
  · rw [← lex_reachable q L]
    constructor
    · rintro ⟨r,hr⟩
      have w := (forget_walk q hr).reach
      rw [forget_bound q (supported q (by simp)),forget_bound q (supported q (by simp))] at w
      exact w
    · rintro ⟨r,hr⟩
      exact (lift_walk q hv hr).reach


end RestorableShortestPaths.AppendixTree.Comb
