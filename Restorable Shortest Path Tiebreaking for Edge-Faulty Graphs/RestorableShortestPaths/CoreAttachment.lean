import RestorableShortestPaths.CoreCover

/-!
# Distributed attachment edges

One bit per neighbor announces center status. A second bit announces
whether the sender has too few center neighbors and hence keeps its entire
list. The two flags and local data determine both endpoints' decisions.
The algorithm keeps every edge to a center, allowing a direct finite
implementation without requiring any coordinated tie selection.
-/

namespace RestorableShortestPaths.Distributed.Sample

open Cluster Local

variable {n d k f M : Nat} {G J : Graph (Fin n)} {P : Neighbors n}
  {C : Finset (Fin n)} {N : Finset (Fin n)} {x y : Fin n}

def star (ports : List (Fin n)) (isCenter : Fin n → Bool) : Finset (Fin n) :=
  ports.toFinset.filter fun y => isCenter y

def short (ports : List (Fin n)) (isCenter : Fin n → Bool) (f : Nat) : Bool :=
  decide ((star ports isCenter).card ≤ f)

def attach (ports : List (Fin n)) (isCenter : Fin n → Bool) (f : Nat) : Finset (Fin n) :=
  if short ports isCenter f then ports.toFinset else star ports isCenter

def bit (C : Finset (Fin n)) (y : Fin n) : Bool := decide (y ∈ C)

def arcs (P : Neighbors n) (C : Finset (Fin n)) (f : Nat) : Finset (Arc (Fin n)) :=
  Finset.univ.biUnion fun x => (attach (P x) (bit C) f).image (fun y => (x,y))

theorem attach_local (ports : List (Fin n)) {u v : Fin n → Bool}
    (h : ∀ y ∈ ports, u y = v y) :
    short ports u f = short ports v f ∧ attach ports u f = attach ports v f := by
  have he : star ports u = star ports v := by
    ext y
    by_cases hy : y ∈ ports
    · simp [star,hy,h y hy]
    · simp [star,hy]
  simp [attach,short,he]

theorem star_eq (hp : Input G P) (C : Finset (Fin n)) (x : Fin n) :
    star (P x) (bit C) = neighbors G x ∩ C := by
  ext y
  simp [star,bit,hp x y]

theorem ports_eq (hp : Input G P) (x : Fin n) : (P x).toFinset = neighbors G x := by
  ext y
  simp [hp x y]

theorem attach_eq (hp : Input G P) (C : Finset (Fin n)) (x : Fin n) (f : Nat) :
    attach (P x) (bit C) f =
      if (neighbors G x ∩ C).card ≤ f then neighbors G x else neighbors G x ∩ C := by
  simp only [attach,short,star_eq hp,ports_eq hp,decide_eq_true_eq]

theorem arcs_iff : (x,y) ∈ arcs P C f ↔ y ∈ attach (P x) (bit C) f := by simp [arcs]

theorem endpoint_rule (hp : Input G P) (ha : G.adj x y) :
    (graphOf (arcs P C f)).adj x y ↔
      short (P x) (bit C) f = true ∨ short (P y) (bit C) f = true ∨
        bit C x = true ∨ bit C y = true := by
  have hx : x ≠ y := fun he => G.loopless (he ▸ ha)
  have hy := G.symm ha
  change _ ∧ (_ ∨ _) ↔ _
  simp only [arcs_iff,attach_eq hp,short,star_eq hp,bit,decide_eq_true_eq]
  split <;> split <;> simp_all [mem_neighbors]
  grind

theorem sub (hp : Input G P) (C : Finset (Fin n)) (f : Nat) :
    Subgraph (graphOf (arcs P C f)) G := by
  have h {x y : Fin n} (hm : (x,y) ∈ arcs P C f) : G.adj x y := by
    rw [arcs_iff,attach_eq hp] at hm
    split at hm
    · exact mem_neighbors.mp hm
    · exact mem_neighbors.mp (Finset.mem_inter.mp hm).1
  intro x y ha
  exact ha.2.elim h (fun hy => G.symm (h hy))

theorem contains (hp : Input G P) (C : Finset (Fin n)) (f : Nat) :
    data G C f ⊆ arcs P C f := by
  rintro ⟨x,y⟩ hy
  rw [arcs_iff,attach_eq hp]
  have h := mem_data.mp hy
  split
  · exact pick_subset _ _ _ h
  · rename_i hne
    have hle : f+1 ≤ (neighbors G x ∩ C).card := by omega
    rw [pick,dite_eq_left hle] at h
    exact (Finset.exists_subset_card_eq hle).choose_spec.1 h

theorem spanner (hp : Input G P) (hj : Preserver G J C C f) :
    Spanner G (J.join (graphOf (arcs P C f))) f 4 := by
  have hsub : Subgraph (J.join (graphOf (data G C f))) (J.join (graphOf (arcs P C f))) :=
    fun ha => ha.imp id (fun h => graphOf_mono (contains hp C f) h)
  refine ⟨Subgraph.join hj.1 (sub hp C f),?_⟩
  intro F hv hf s t p h
  obtain ⟨q,hq,hl⟩ := (Cluster.correct hj).2 F hv hf s t p h
  exact ⟨q,hq.mono (hsub.without F),hl⟩

theorem arc_count (hp : Input G P) (h : Enough G f d k M C) :
    (arcs P C f).card ≤ n*((f+1)*(d*k)+M*k) := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _x : Fin n, ((f+1)*(d*k)+M*k) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.card_image_le.trans
      rw [attach_eq hp]
      split
      · rename_i hle
        have hn := h.2 x
        omega
      · exact (Finset.card_le_card Finset.inter_subset_right).trans
          (h.1.trans (Nat.le_add_left _ _))
    _ = _ := by simp

theorem join_count (hp : Input G P) (h : Enough G f d k M C) (J : Graph (Fin n)) :
    (edges (J.join (graphOf (arcs P C f)))).card ≤
      (edges J).card + n*((f+1)*(d*k)+M*k) := by
  exact (join_card _ _).trans (Nat.add_le_add_left
    ((graphOf_count _).trans (arc_count hp h)) _)

end RestorableShortestPaths.Distributed.Sample
