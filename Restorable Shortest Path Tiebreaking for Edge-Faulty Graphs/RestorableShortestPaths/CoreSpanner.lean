import RestorableShortestPaths.CoreCenters

/-!
# Additive spanners under edge failures (Lemma 32)

Work with arbitrary walks. Keeping an equal or shorter walk plus at most
four extra hops suffices for shortest-path distances, and imposes no
reachability assumption on the original graph. Each vertex either retains
every incident edge or retains an edge to a center after the failures.
-/

namespace RestorableShortestPaths

universe u

variable {V : Type u} {G H J : Graph V} {C : Finset V} {f σ : Nat}
  {s t x y : V} {F p q : Route V}

def Graph.join (G H : Graph V) : Graph V where
  adj x y := G.adj x y ∨ H.adj x y
  symm := fun h => h.imp G.symm H.symm
  loopless := fun h => h.elim G.loopless H.loopless

theorem Graph.join_left (G H : Graph V) : Subgraph G (G.join H) := fun h => Or.inl h

theorem Graph.join_right (G H : Graph V) : Subgraph H (G.join H) := fun h => Or.inr h

theorem Subgraph.join (h : Subgraph H G) (k : Subgraph J G) : Subgraph (H.join J) G :=
  fun ha => ha.elim h k

theorem distance_witness (he : distance H s t = distance G s t) (hw : Walk G s t p) :
    ∃ q, Walk H s t q ∧ q.length ≤ p.length := by
  obtain ⟨a,ha⟩ := hw.reach.shortest
  rw [ha.distance] at he
  have hj : Reach H s t := by
    by_contra h
    rw [distance_unreachable h] at he
    contradiction
  obtain ⟨q,hq⟩ := hj.shortest
  rw [hq.distance] at he
  exact ⟨q,hq.walk,(Option.some.inj he).le.trans (ha.min p hw)⟩

/-- Definition 6 on all vertex pairs, in walk form. Equivalence to the
optional-distance formulation is proved below. -/
def Spanner (G H : Graph V) (f k : Nat) : Prop :=
  Subgraph H G ∧ ∀ F, Valid G F → F.length ≤ f → ∀ s t p, Walk (G.without F) s t p →
    ∃ q, Walk (H.without F) s t q ∧ q.length ≤ p.length + k

theorem spanner_iff {k : Nat} :
    Spanner G H f k ↔ Subgraph H G ∧
      ∀ F, Valid G F → F.length ≤ f → ∀ s t d, distance (G.without F) s t = some d →
        ∃ d', distance (H.without F) s t = some d' ∧ d' ≤ d+k := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro F hv hf s t d hd
    have hj : Reach (G.without F) s t := by
      by_contra hn
      rw [distance_unreachable hn] at hd
      contradiction
    obtain ⟨p,hp⟩ := hj.shortest
    rw [hp.distance] at hd
    obtain ⟨q,hq,hqle⟩ := h F hv hf s t p hp.walk
    obtain ⟨a,ha⟩ := hq.reach.shortest
    exact ⟨_,ha.distance,(ha.min _ hq).trans
      (hqle.trans (Nat.add_le_add_right (Option.some.inj hd).le _))⟩
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro F hv hf s t p hp
    obtain ⟨a,ha⟩ := hp.reach.shortest
    obtain ⟨d,hd,hle⟩ := h F hv hf s t _ ha.distance
    have hj : Reach (H.without F) s t := by
      by_contra hn
      rw [distance_unreachable hn] at hd
      contradiction
    obtain ⟨q,hq⟩ := hj.shortest
    rw [hq.distance] at hd
    exact ⟨q,hq.walk,(Option.some.inj hd).le.trans
      (hle.trans (Nat.add_le_add_right (ha.min _ hp) _))⟩

namespace Cluster

/-- After the failures, either every needed edge is present at a vertex,
or that vertex can still reach a center in one hop. -/
def Attached (G H : Graph V) (C : Finset V) : Prop :=
  ∀ x, (∀ y, G.adj x y → H.adj x y) ∨ ∃ c ∈ C, H.adj x c

private theorem first (h : Attached G H C) (hp : Walk G s t p) :
    Walk H s t p ∨ ∃ x c a b, p = a ++ b ∧ Walk H s x a ∧ Walk G x t b ∧ c ∈ C ∧ H.adj x c := by
  induction hp with
  | nil => exact Or.inl (.nil _)
  | @cons s y t p hadj hw ih =>
    rcases h s with hall | ⟨c,hc,hsc⟩
    · rcases ih with htail | ⟨x,c,a,b,rfl,ha,hb,hc,hxc⟩
      · exact Or.inl (.cons (hall _ hadj) htail)
      · exact Or.inr ⟨x,c,(s,y)::a,b,rfl,.cons (hall _ hadj) ha,hb,hc,hxc⟩
    · exact Or.inr ⟨s,c,[],_,rfl,.nil _,.cons hadj hw,hc,hsc⟩

theorem plus_four (h : Attached G H C) (hs : Subgraph H G)
    (hpres : ∀ c ∈ C, ∀ d ∈ C, distance J c d = distance G c d)
    (hsub : Subgraph J H) (hp : Walk G s t p) :
    ∃ q, Walk H s t q ∧ q.length ≤ p.length + 4 := by
  rcases first h hp with hw | ⟨x,c,a,b,rfl,ha,hb,hc,hxc⟩
  · exact ⟨_,hw,by omega⟩
  rcases first h hb.reverse with hw | ⟨y,d,r,m,he,hr,hm,hd,hyd⟩
  · have hh := ha.append hw.reverse
    rw [rev_rev] at hh
    exact ⟨_,hh,by omega⟩
  have hmid : Walk G c d ((c,x) :: (rev m ++ [(y,d)])) :=
    .cons (G.symm (hs hxc)) (hm.reverse.append (.single (hs hyd)))
  obtain ⟨q,hq,hle⟩ := distance_witness (hpres c hc d hd) hmid
  have hnew := ha.append (Walk.cons hxc ((hq.mono hsub).append (Walk.cons (H.symm hyd) hr.reverse)))
  refine ⟨_,hnew,?_⟩
  have hlen := congrArg List.length he
  simp only [List.length_append,List.length_cons,List.length_nil,rev_length] at hlen hle ⊢
  omega

variable [Fintype V]

noncomputable def neighbors (G : Graph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.adj x)

@[simp] theorem mem_neighbors : y ∈ neighbors G x ↔ G.adj x y := by
  classical
  simp [neighbors]

variable [DecidableEq V]

noncomputable def data (G : Graph V) (C : Finset V) (f : Nat) : Finset (Arc V) :=
  Finset.univ.biUnion fun x => (pick (neighbors G x) C f).image (fun y => (x,y))

@[simp] theorem mem_data : (x,y) ∈ data G C f ↔ y ∈ pick (neighbors G x) C f := by
  simp [data]

theorem data_sub (G : Graph V) (C : Finset V) (f : Nat) : Subgraph (graphOf (data G C f)) G := by
  intro x y ha
  rcases ha.2 with h | h
  · exact mem_neighbors.mp (pick_subset _ _ _ (mem_data.mp h))
  · exact G.symm (mem_neighbors.mp (pick_subset _ _ _ (mem_data.mp h)))

theorem data_adj (h : y ∈ pick (neighbors G x) C f) : (graphOf (data G C f)).adj x y := by
  have hadj := mem_neighbors.mp (pick_subset _ _ _ h)
  exact ⟨fun hxy => G.loopless (hxy ▸ hadj),Or.inl (mem_data.mpr h)⟩

theorem data_card (G : Graph V) (C : Finset V) (f : Nat) :
    (data G C f).card ≤ ∑ x : V, (pick (neighbors G x) C f).card :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))

/-- Assign each failed edge at most one blocked neighbor of x. -/
def blockedAt (x : V) (e : Arc V) : V := if e.1 = x then e.2 else e.1

omit [Fintype V] in
theorem blocked_eq (e : Arc V) (h : SameEdge e (x,y)) : blockedAt x e = y := by
  obtain ⟨u,v⟩ := e
  rcases h with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [blockedAt]
  · change (x,y) = (v,u) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [blockedAt]
    grind

theorem survives (G : Graph V) (C : Finset V) (hf : F.length ≤ f) :
    Attached (G.without F) ((graphOf (data G C f)).without F) C := by
  intro x
  rcases pick_spec (neighbors G x) C f with hall | ⟨hsub,hcount⟩
  · left
    intro y ha
    obtain ⟨hadj,hfree⟩ := (Graph.without_adj _).mp ha
    rw [Graph.without_adj]
    exact ⟨data_adj (by rw [hall]; exact mem_neighbors.mpr hadj),hfree⟩
  · right
    let B := (F.map (blockedAt x)).toFinset
    have hB : B.card ≤ f := by
      have hh := List.toFinset_card_le (l := F.map (blockedAt x))
      rw [List.length_map] at hh
      exact hh.trans hf
    have hnot : ¬ pick (neighbors G x) C f ⊆ B := fun h =>
      Nat.not_succ_le_self f (hcount.ge.trans ((Finset.card_le_card h).trans hB))
    obtain ⟨c,hc,hc'⟩ := Finset.not_subset.mp hnot
    refine ⟨c,(Finset.mem_inter.mp (hsub hc)).2,(Graph.without_adj _).mpr ⟨data_adj hc,?_⟩⟩
    intro e he hbad
    exact hc' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,blocked_eq e hbad⟩))

omit [DecidableEq V] [Fintype V] in
theorem grows (h : Attached G J C) (hs : Subgraph J H) : Attached G H C := by
  intro x
  rcases h x with hall | ⟨c,hc,hc'⟩
  · exact Or.inl (fun y ha => hs (hall y ha))
  · exact Or.inr ⟨c,hc,hs hc'⟩

theorem correct (h : Preserver G J C C f) : Spanner G (J.join (graphOf (data G C f))) f 4 := by
  have hsub : Subgraph (J.join (graphOf (data G C f))) G := Subgraph.join h.1 (data_sub _ _ _)
  refine ⟨hsub,?_⟩
  intro F hv hf s t p hp
  have ha := survives G C hf
  exact plus_four (grows ha (Subgraph.without (Graph.join_right _ _) F)) (hsub.without F)
    (h.2 F hv hf) (Subgraph.without (Graph.join_left _ _) F) hp

theorem join_card (H J : Graph V) :
    (edges (H.join J)).card ≤ (edges H).card + (edges J).card := by
  have hsub : edges (H.join J) ⊆ edges H ∪ edges J := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edges] at he
      rw [Finset.mem_union,mem_edges,mem_edges]
      exact he
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Select the centers first. Any preserver on those centers can be
plugged in. For positive f the attachment term is at most 2fn²/σ. -/
theorem reduction (G : Graph V) (hσ : σ ≤ Fintype.card V) (f : Nat) :
    ∃ C : Finset V, C.card = σ ∧ ∀ J, Preserver G J C C f →
      ∃ H, Spanner G H f 4 ∧
        σ * (edges H).card ≤ σ * (edges J).card + (f+1) * Fintype.card V ^ 2 := by
  obtain ⟨C,hC,hcount⟩ := select (neighbors G) hσ f
  refine ⟨C,hC,?_⟩
  intro J hJ
  refine ⟨_,correct hJ,?_⟩
  have hle := (graphOf_count (data G C f)).trans (data_card _ _ _)
  apply (Nat.mul_le_mul_left σ (join_card _ _)).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ hle).trans hcount) _

end Cluster

/-- Lemma 32 for a positive fault budget and positive center count.
The explicit bound σ|E(H)| ≤ σg + 2fn² also subsumes the stated nf term. -/
theorem lemma32 [Fintype V] [DecidableEq V] (G : Graph V) (hf : 0 < f) (hpos : 0 < σ)
    (hσ : σ ≤ Fintype.card V) (g : Nat)
    (hp : ∀ C : Finset V, C.card = σ → ∃ J, Preserver G J C C f ∧ (edges J).card ≤ g) :
    ∃ H, Spanner G H f 4 ∧ σ * (edges H).card ≤ σ * g + 2 * f * Fintype.card V ^ 2 ∧
      (edges H).card ≤ g + (2 * f * Fintype.card V ^ 2) / σ := by
  obtain ⟨C,hC,hred⟩ := Cluster.reduction G hσ f
  obtain ⟨J,hJ,hg⟩ := hp C hC
  obtain ⟨H,hsp,hbound⟩ := hred J hJ
  have hh : σ * (edges H).card ≤ σ * g + 2 * f * Fintype.card V ^ 2 :=
    hbound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hg)
      (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨H,hsp,hh,?_⟩
  have hh' : (edges H).card - g ≤ (2 * f * Fintype.card V ^ 2) / σ := by
    rw [Nat.le_div_iff_mul_le hpos,Nat.mul_comm,Nat.mul_sub]
    omega
  omega

end RestorableShortestPaths
