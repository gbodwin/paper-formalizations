import RestorableShortestPaths.PreserverLowerTree

namespace RestorableShortestPaths.PreserverLower
open AppendixTree
variable {ds : List ℕ}

/-- Physical vertex type of the stretched comb. Reversed node names give
a single parent operation by dropping the first symbol. -/
abbrev Vertex (ds : List ℕ) := {v : Node // v.reverse ∈ PreserverLower.nodes ds}
def treeOn (ds : List ℕ) : Graph (Vertex ds) where
  adj u v := tree.adj u.val v.val
  symm := fun h => tree.symm h
  loopless := fun h => tree.loopless h

def supported (p : Leaf ds) (w : Node) (h : w.reverse <+: word p) : Vertex ds :=
  ⟨w,by rw [List.prefix_iff_eq_take] at h; simpa only [←h] using all_prefix p w.reverse.length⟩

def root (p : Leaf ds) : Vertex ds := supported p [] (by simp)
def tip (p : Leaf ds) : Vertex ds := supported p (word p).reverse (by simp)

theorem tip_inj : Function.Injective (@tip ds) := by
  intro p q h
  have eq : (word p).reverse=(word q).reverse := congrArg Subtype.val h
  have h1 := depth_rank p
  have h2 := depth_rank q
  rw [List.reverse_injective eq] at h1
  exact rank_injective (by omega)

def liftWord (p : Leaf ds) (w : Node) : Vertex ds :=
  if h : w.reverse ∈ PreserverLower.nodes ds then ⟨w,h⟩ else root p

theorem lift_val (p : Leaf ds) {w : Node} (h : w.reverse ∈ PreserverLower.nodes ds) :
    (liftWord p w).val=w := by simp [liftWord,h]

theorem lift_on (p q : Leaf ds) {w : Node} (hw : w.reverse <+: word q) :
    (liftWord p w).val=w := lift_val p (supported q w hw).2

def liftArc (p : Leaf ds) (e : Arc Node) : Arc (Vertex ds) :=
  (liftWord p e.1,liftWord p e.2)
def forgetArc (e : Arc (Vertex ds)) : Arc Node := (e.1.val,e.2.val)
def deleted (p : Leaf ds) : Route (Vertex ds) := (faults p).map (liftArc p)

theorem live_edge (p : Leaf ds) {e : Arc Node} (he : e ∈ faults p) :
    tree.adj e.1 e.2 ∧ (liftWord p e.1).val=e.1 ∧ (liftWord p e.2).val=e.2 := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  obtain ⟨q,hq⟩ := realized p _ hw
  have hne : w.reverse ≠ [] := by simpa using nonempty_label p _ hw
  rcases hr : w.reverse with _|⟨b,u⟩
  · contradiction
  have htop : (b::u).reverse <+: word q := by simpa only [←hr,List.reverse_reverse] using hq
  have hparent : u.reverse <+: word q := (List.prefix_append u.reverse [b]).trans
    (by simpa only [List.reverse_cons] using htop)
  simp only [edgeOf,hr,List.tail_cons]
  exact ⟨Or.inr ⟨b,rfl⟩,lift_on p q htop,lift_on p q hparent⟩

theorem legal (p : Leaf ds) : Valid (treeOn ds) (deleted p) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨h,hu,hv⟩ := live_edge p ha
  change tree.adj (liftWord p a.1).val (liftWord p a.2).val
  rwa [hu,hv]

theorem forget_walk (p : Leaf ds) {s t : Vertex ds} {r : Route (Vertex ds)}
    (hw : Walk ((treeOn ds).without (deleted p)) s t r) :
    Walk (tree.without (faults p)) s.val t.val (r.map forgetArc) := by
  induction hw with
  | nil => exact .nil _
  | @cons s v t r h _ ih =>
    obtain ⟨ha,hf⟩ := (Graph.without_adj _).mp h
    refine .cons ((Graph.without_adj _).mpr ⟨ha,?_⟩) ih
    intro e he eq
    apply hf _ (List.mem_map_of_mem he)
    have emb (u : Vertex ds) : liftWord p u.val=u := Subtype.ext (lift_val p u.2)
    rcases eq with eq|eq
    · subst e; exact Or.inl (by simp [liftArc,emb])
    · have heq : e=(v.val,s.val) := by simpa using (congrArg Prod.swap eq).symm
      subst e; exact Or.inr (by simp [liftArc,emb])

theorem ascend (p : Leaf ds) (w : Node) (hw : w.reverse <+: word p) :
    Walk (treeOn ds) (liftWord p w) (root p) ((toRoot w).map (liftArc p)) := by
  induction w with
  | nil =>
    have eq : liftWord p []=root p := Subtype.ext (lift_on p p (by simp))
    exact eq ▸ Walk.nil _
  | cons b w ih =>
    have hpar : w.reverse <+: word p := (List.prefix_append w.reverse [b]).trans
      (by simpa only [List.reverse_cons] using hw)
    refine .cons ?_ (ih hpar)
    change tree.adj (liftWord p (b::w)).val (liftWord p w).val
    rw [lift_on p p hw,lift_on p p hpar]
    exact Or.inr ⟨b,rfl⟩

theorem own (p : Leaf ds) :
    ∃ r, Walk ((treeOn ds).without (deleted p)) (root p) (tip p) r ∧ r.length=(word p).length := by
  let w := (word p).reverse
  let r := toRoot w
  have hw := ascend p w (by simp [w])
  have back : Walk ((treeOn ds).without (deleted p)) (liftWord p w) (root p) (r.map (liftArc p)) := by
    apply hw.transfer
    rintro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    apply (Graph.without_adj _).mpr
    refine ⟨hw.mem_adj (List.mem_map_of_mem hb),?_⟩
    intro e he eq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,hc₁,hc₂⟩ := live_edge p hc
    have upward_support {v : Node} (h : v ∈ vertices [] (toRoot w)) : v.reverse <+: word p := by
      have suffix (a : Node) : v ∈ vertices [] (toRoot a) → v <:+ a := by
        induction a with
        | nil => intro h; simp [vertices,toRoot] at h; simp [h]
        | cons b a ih =>
          intro hv
          rcases (List.mem_cons.mp (show v ∈ (b::a)::vertices [] (toRoot a) from hv)) with rfl|h
          · exact ⟨[],rfl⟩
          · exact (ih h).trans (List.suffix_cons ..)
      simpa [w] using (suffix w h).reverse
    have h₁ := lift_on p p (upward_support (mem_source hb _))
    have h₂ := lift_on p p (upward_support ((rootWalk w).mem_target hb))
    have bad : ¬ Avoids (route p) c := by
      rw [route,avoids_rev,not_avoids]
      rcases eq with eq|eq
      · left
        have h : b=c := by simpa only [forgetArc,liftArc,Prod.mk.eta,h₁,h₂,hc₁,hc₂] using congrArg forgetArc eq
        exact h ▸ hb
      · right
        have h : b=c.swap := by simpa only [forgetArc,liftArc,Prod.swap,Prod.mk.eta,h₁,h₂,hc₁,hc₂] using congrArg forgetArc eq
        exact h ▸ hb
    exact Nat.lt_irrefl _ ((rank_before p p).mp ((physical p p).mp ⟨c,hc,bad⟩))
  have tipEq : liftWord p w=tip p := Subtype.ext (lift_on p p (by simp [w]))
  exact ⟨_,tipEq ▸ back.reverse,by simp [r,w]⟩

theorem shortest_forces (p q : Leaf ds) {r : Route (Vertex ds)}
    (hw : Walk ((treeOn ds).without (deleted p)) (root p) (tip q) r)
    (hl : r.length ≤ (word p).length) : q=p := by
  have fw := forget_walk p hw
  obtain ⟨b,hb⟩ := fw.reach.shortest
  have eq := from_root_unique (hb.walk.mono (tree.without_sub _)) hb.simple
  have before : ¬p.before q := by
    intro cross
    obtain ⟨e,he,bad⟩ := (physical p q).mpr cross
    have sub : Subgraph (tree.without (faults p)) (tree.delete e) :=
      fun ha => ⟨((Graph.without_adj _).mp ha).1,((Graph.without_adj _).mp ha).2 e he⟩
    have hh := (hb.walk.mono sub).of_delete.2
    rw [eq] at hh
    exact bad hh
  have length_le := hb.min _ fw
  change b=rev (toRoot (word q).reverse) at eq
  simp only [eq,rev_length,root_length,List.length_reverse,List.length_map] at length_le
  have := depth_rank q
  have := depth_rank p
  exact rank_injective (by have := Nat.le_of_not_gt (fun h => before ((rank_before ..).mpr h)); omega)

end RestorableShortestPaths.PreserverLower
