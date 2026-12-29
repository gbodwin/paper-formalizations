import History.Tokens
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}
variable [NeZero u]

def fromPort (hk : 0 < k) (a : Fin u) (r : Fin k → Fin m) : Ground m u k :=
  embed a 0 (first hk (fun i => ⟨(r i,0),mem_univ _⟩))
def toPort (hk : 0 < k) (b : Fin u) (r : Fin k → Fin m) : Ground m u k :=
  embed 0 b (last hk (fun i => ⟨(r i,1),mem_univ _⟩))
def request (hk : 0 < k) (q : Request m u k) : Ground m u k × Ground m u k :=
  (fromPort hk q.1 q.2.2.2,toPort hk q.2.1 (fun i => q.2.2.1 + q.2.2.2 i))
def subset (m u : ℕ) [NeZero u] (hk : 0 < k) :=
  (univ.image fun z : Fin u × (Fin k → Fin m) => fromPort hk z.1 z.2) ∪
  (univ.image fun z : Fin u × (Fin k → Fin m) => toPort hk z.1 z.2)

omit [NeZero u] in
lemma budget [NeZero u] (hk : 0 < k) :
    (subset m u hk).card ≤ 2*u*m^k := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  exact le_of_eq (by ring)

lemma active (hk : 0 < k) (q : Request m u k) :
    request hk q ∈ subset m u hk ×ˢ subset m u hk :=
  mem_product.mpr ⟨mem_union_left _ (mem_image.mpr ⟨(q.1,q.2.2.2),mem_univ _,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨(q.2.1,fun i => q.2.2.1 + q.2.2.2 i),mem_univ _,rfl⟩)⟩

lemma liftPath (hk : 0 < k) (q : Request m u k) :
    (net m u k).edist (request hk q).1 (request hk q).2 ≤
    (large m u k).edist (first hk (left q)) (last hk (right q)) := by
  let s := (Clique.family m).start q.2.2
  let t := (Clique.family m).finish q.2.2
  have a (i) : (Clique.base m).Adj (vec s i) (vec t i) :=
    (show (0:Fin 2) ≠ 1 by decide)
  obtain ⟨p,hp⟩ := canonical hk s t (fun i => (a i).reachable)
  have e : (request hk q).1 = embed q.1 q.2.1 (first hk s) := rfl
  have f : (request hk q).2 = embed q.1 q.2.1 (last hk t) := rfl
  rw [e,f]
  apply (edist_le (p.map (embed q.1 q.2.1))).trans
  obtain ⟨w,_⟩ := canonical hk (left q) (right q) (fun i => (tagged q i).reachable)
  rw [Walk.length_map,hp,← w.reachable.coe_dist_eq_edist,
    exact_distance hk (left q) (right q) (fun i => (tagged q i).reachable)]
  apply le_of_eq
  congr 2
  apply sum_congr rfl
  intro i _
  exact (dist_eq_one_iff_adj.mpr (a i)).trans (dist_eq_one_iff_adj.mpr (tagged q i)).symm

theorem force (hk : 0 < k) (H : SimpleGraph (Ground m u k))
    (hs : Spans (net m u k) H (subset m u hk ×ˢ subset m u hk) (2*k-1)) :
    u^2*m^(k+1) ≤ H.edgeFinset.card := by
  let f : Ground m u k ↪ Big m u k := ⟨Subtype.val,Subtype.val_injective⟩
  have sub : H.map f ≤ large m u k := map_le_iff_le_comap.mpr hs.1
  have keep (q : Request m u k) : ∃ i, charge q i ∈ (H.map f).edgeSet := by
    have h := (hs.2 _ (active hk q)).trans (add_le_add_left (liftPath hk q) _)
    rw [← Threshold.preserve H f] at h
    have color : TwoColor (bip m u) := ⟨fun x => x.1.2,fun _ _ e => e⟩
    obtain ⟨i,hi⟩ := survives hk (u := left q) (v := right q)
      (fun i => (tagged q i).reachable) color sub h
    exact ⟨i,hi _ (adjacent_requires (tagged q i))⟩
  choose l hl using keep
  have c : (univ : Finset (Request m u k)).card ≤ (H.map f).edgeFinset.card :=
    card_le_card_of_injOn (fun q => charge q (l q))
      (fun q _ => mem_edgeFinset.mpr (hl q)) (fun q _ r _ he => recover q r _ _ he)
  rw [Threshold.map_count] at c
  simp only [Request,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] at c
  apply le_trans _ c
  exact le_of_eq (by ring)
end
end History
