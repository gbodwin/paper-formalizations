import LightEFTSpanners.CorrectedPackingCopies

/-! From original seed keys to the forest edge lists consumed by
the corrected host generator. The two tagged copies provide the
congestion proof. No optimization, existence witness or guessed
coloring is an argument to the executable. -/
namespace LightEFTSpanners.Pack
open Finset SimpleGraph ConnectivityCuts Raw Raw.Binary LightSpanners
  StoredForestHosts HostCounting CorrectedVoting
variable {n q k : ℕ}

def writeRows (ks : List (Key n)) (A : Finset (CopyKey n)) : Hosts.Edges n :=
  let T := trimmed ks A
  (ks.filter fun e => decide (e ∈ T)).map ends

def render (ks : List (Key n)) (A : Colors (CopyKey n) k) : Hosts.Forests n k :=
  read (freeze (List.finRange k) (fun i => writeRows ks (A i)))

def build (ks : List (Key n)) (q : ℕ) : Hosts.Forests n (q+1) :=
  render ks (allocate copies (duplicated ks) (q+1))

def produce (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ) :=
  build ((restrictRows xs Z).map Row.key) q

theorem render_graph (ks : List (Key n)) (A : Colors (CopyKey n) k) (i : Fin k) :
    family (render ks A) i = edgeGraph (trimmed ks (A i)) := by
  have he : StoredSample.edgeSet (writeRows ks (A i)) = trimmed ks (A i) := by
    ext e
    simp only [StoredSample.edgeSet,writeRows,List.mem_toFinset,List.mem_map,
      List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨f,⟨_,hf⟩,rfl⟩,h⟩
      rw [ends_key] at h
      exact h ▸ hf
    · intro h
      exact ⟨ends e,⟨e,⟨((trimmed_spec ks (A i)).2.1 e h).1,h⟩,rfl⟩,ends_key _⟩
  simp only [family,render,read_freeze,ExecutableVoting.graph,he]

theorem produce_length (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ) (i : Fin (q+1)) :
    (produce xs Z q i).length ≤ xs.length := by
  simp only [produce,build,render,read_freeze,writeRows,List.length_map]
  exact (List.length_filter_le ..).trans (by
    rw [List.length_map]
    exact List.length_filter_le ..)

/-- Actual tables for both the allocation and the rendered result. -/
@[noinline] def outputTable (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ) :=
  let ks := (restrictRows xs Z).map Row.key
  let es := duplicated ks
  let A := descend es (q+1) es.length (freeze es copies) es.toFinset
  freeze (List.finRange (q+1)) (fun i => writeRows ks (read A i))

theorem outputTable_eq (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ) :
    read (outputTable xs Z q) = produce xs Z q := rfl

attribute [local instance] Classical.propDecidable
variable {ks : List (Key n)} {A : Colors (CopyKey n) k}

theorem two_copies (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (ks : List (Key n)) (e : Key n) :
    (hosts univ (fun i => (family (render ks A) i).edgeFinset) e).card ≤ 2 := by
  let H := hosts univ (fun i => (family (render ks A) i).edgeFinset) e
  have hex (i : Fin k) (hi : i ∈ H) : ∃ b, (b,e) ∈ A i := by
    have hm : e ∈ (family (render ks A) i).edgeFinset := (mem_filter.mp hi).2
    rw [render_graph,mem_edgeFinset,mem_edgeGraph] at hm
    exact ((trimmed_spec ks (A i)).2.1 e hm.1).2
  choose! b hb using hex
  have hle : H.card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn b
    · exact fun i _ => mem_univ (b i)
    · intro i hi j hj hij
      by_contra hn
      exact disjoint_left.mp (hA hn) (hb i hi) (by rw [hij]; exact hb j hj)
  simpa only [card_univ,Fintype.card_bool] using hle

theorem render_spec {G : SimpleGraph (Fin n)} {A : Colors (CopyKey n) (q+1)}
    (hq : IsFTConnectivityPreserver G (edgeGraph ks.toFinset) q)
    (ha : Connects copies (duplicated ks).toFinset A) :
    Packing G (edgeGraph ks.toFinset) (family (render ks A)) := by
  refine ⟨?_,?_,two_copies ha.disj ks⟩
  · intro i
    rw [render_graph]
    refine ⟨?_,acyclic_of_forest (trimmed_spec _ _).1⟩
    intro u v he
    exact ⟨List.mem_toFinset.mpr ((trimmed_spec ks (A i)).2.1 _ he.1).1,he.2⟩
  · intro a b he hn i
    rw [render_graph]
    exact project_joins (ha.sub i)
      (ha.keep a b (double_robust ks (hq.missing_edge_edgeReachable he hn)) i)

theorem build_spec {G : SimpleGraph (Fin n)}
    (hq : IsFTConnectivityPreserver G (edgeGraph ks.toFinset) q) :
    Packing G (edgeGraph ks.toFinset) (family (build ks q)) :=
  render_spec hq (allocate_spec (Nat.succ_pos q) (copies_even ks))

theorem produce_spec {xs : List (Row n)} (hv : Valid xs) {Z : Finset (Key n)}
    (hq : IsFTConnectivityPreserver (graph xs) (edgeGraph Z) q) :
    Packing (graph xs) (edgeGraph Z) (family (produce xs Z q)) := by
  have hh := restrict_graph hv hq.1
  have hr : IsFTConnectivityPreserver (graph xs) (graph (restrictRows xs Z)) q :=
    hh.symm ▸ hq
  have h := build_spec (ks:=(restrictRows xs Z).map Row.key) hr
  unfold graph at hh
  rw [hh] at h
  exact h

end LightEFTSpanners.Pack
