import Better.Packing
import Better.Hub
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {c : V} {P : Ledger V}
  {W : OrderPlan I}

noncomputable def rim (G : SimpleGraph V) (S : Finset V) (c : V) (r : ℕ) :=
  S.attach.filter fun v => G.edist c v.val = ↑r

theorem rim_size (G : SimpleGraph V) (S : Finset V) (c : V) (r : ℕ) :
    (rim G S c r).card ≤ (layer G c r).card := by
  exact card_le_card_of_injOn Subtype.val (fun _ h => in_layer.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ eq => Subtype.ext eq)

/-- Crossing is proved for shortest routes in the induced graph, where the
paper requires the preserver. The layer is measured in the original graph. -/
theorem via_rim (G : SimpleGraph V) (S : Finset V) (c : V) (s : ℕ) (u v : ↥S)
    (lo : G.edist c u.val < ↑s) (hi : ↑s ≤ G.edist c v.val)
    (finite : (G.induce (S : Set V)).Reachable u v) :
    ∃ z ∈ rim G S c s, Via (G.induce (S : Set V)) z u v := by
  classical
  let A := G.induce (S : Set V)
  obtain ⟨n,eq,_⟩ := ENat.le_natCast_iff.mp (component_bound finite)
  obtain ⟨w⟩ := walk_of_edist eq
  have ex : ∃ i, ↑s ≤ G.edist c (w.atV i).val := ⟨n,by rwa [w.last]⟩
  let i := Nat.find ex
  have lb : ↑s ≤ G.edist c (w.atV i).val := Nat.find_spec ex
  have ub : i ≤ n := Nat.find_min' ex (by rwa [w.last])
  have nonzero : i ≠ 0 := by
    intro zero
    rw [zero,w.first] at lb
    exact lo.not_ge lb
  have prev : G.edist c (w.atV (i-1)).val < ↑s :=
    lt_of_not_ge (Nat.find_min ex (show i-1 < i by omega))
  have adj := SimpleGraph.induce_adj.mp (mem_arcs.mp (w.step (i-1) (by omega)))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at adj
  have layerEq := le_antisymm (in_ball.mp (inner_step prev adj)) lb
  refine ⟨w.atV i,mem_filter.mpr ⟨mem_attach _ _,layerEq⟩,?_⟩
  have left := segment_distance eq w (Nat.zero_le i) ub
  have right := segment_distance eq w ub le_rfl
  rw [w.first,Nat.sub_zero] at left
  rw [w.last] at right
  unfold Via
  rw [left,right,← Nat.cast_add,Nat.add_sub_of_le ub,eq]

noncomputable def restrictPairs (S : Finset V) (T : Finset (V × V)) : Finset (↥S × ↥S) := by
  classical exact univ.filter fun q => (q.1.val,q.2.val) ∈ T

omit [Fintype V] in
theorem restrict_mem {S : Finset V} {T : Finset (V × V)} {u v : ↥S} :
    (u,v) ∈ restrictPairs S T ↔ (u.val,v.val) ∈ T := by
  classical simp [restrictPairs]

omit [Fintype V] in
theorem restrict_size (S : Finset V) (T : Finset (V × V)) :
    (restrictPairs S T).card ≤ T.card := by
  classical
  exact card_le_card_of_injOn (fun p => (p.1.val,p.2.val))
    (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (Subtype.ext (congrArg Prod.snd e)))

/-- Before processing any pair, check all possible starts in the core.
Only the outer endpoints require a separator. -/
def Screen (G : SimpleGraph V) (c : V) (r E : ℕ) :=
  let S := ball G c (2*r)
  ∃ X : Finset ↥S, X.card ≤ E ∧ ∀ u v : ↥S,
    G.edist c u.val ≤ r → ↑(2*r : ℕ) ≤ G.edist c v.val →
    (G.induce (S : Set V)).Reachable u v →
    ∃ z ∈ X, Via (G.induce (S : Set V)) z u v

def Gate (I : Initial G H a b D E K F Q₀ Z) (c : V) :=
  let S := I.region c
  ∃ X : Finset ↥S, X.card ≤ E ∧ ∀ u v : ↥S,
    G.edist c u.val ≤ I.R c → ↑(2*I.R c : ℕ) ≤ G.edist c v.val →
    (∃ z, G.Adj u.val z ∧ ¬H.Adj u.val z) →
    (G.induce (S : Set V)).Reachable u v →
    ∃ z ∈ X, Via (G.induce (S : Set V)) z u v

theorem Screen.gate (h : Screen G c (I.R c) E) : Gate I c := by
  obtain ⟨X,k,p⟩ := h
  exact ⟨X,k,fun u v a b _ => p u v a b⟩

theorem thin_screen {s r : ℕ} (lo : r < s) (hi : s ≤ 2*r)
    (size : (layer G c s).card ≤ E) : Screen G c r E := by
  let S := ball G c (2*r)
  refine ⟨rim G S c s,(rim_size G S c s).trans size,?_⟩
  intro u v low high
  exact via_rim G S c s u v (low.trans_lt (by exact_mod_cast lo))
    ((ENat.natCast_le_natCast.mpr hi).trans high)

theorem gate_of_starts (X : Finset V) (k : X.card ≤ E)
    (starts : ∀ u ∈ ball G c (I.R c), ∀ z, G.Adj u z → ¬H.Adj u z → u ∈ X) :
    Gate I c := by
  classical
  let Y := (I.region c).attach.filter fun u => u.val ∈ X
  have sz : Y.card ≤ X.card := card_le_card_of_injOn Subtype.val
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ eq => Subtype.ext eq)
  refine ⟨Y,sz.trans k,?_⟩
  rintro u v hu _ ⟨z,adj,miss⟩ _
  exact ⟨u,mem_filter.mpr ⟨mem_attach _ _,starts _ (in_ball.mpr hu) z adj miss⟩,
    by simp [Via]⟩

/-- The hub condition on the actual induced demand set. -/
theorem Generated.hubs (run : Generated I W P) (hc : c ∈ I.C)
    (gate : Gate I c) (sparse : SparseOrigins I W.key c) :
    let S := I.region c
    let T := restrictPairs S (P c)
    let R := restrictPairs S (innerPairs I P c)
    ∃ X : Finset ↥S, X.card ≤ E ∧ R.card^2 ≤ Fintype.card ↥S * E^2 ∧
      ∀ q ∈ T, q ∉ R → ∃ z ∈ X, Via (G.induce (S : Set V)) z q.1 q.2 := by
  obtain ⟨X,k,pass⟩ := gate
  let S := I.region c
  refine ⟨X,k,?_,?_⟩
  · rw [Fintype.card_coe]
    exact (Nat.pow_le_pow_left (restrict_size _ _) _).trans (run.residual_bound hc sparse)
  rintro ⟨u,v⟩ hq outside
  have m := restrict_mem.mp hq
  have low := in_ball.mp (run.core m).1
  have high : ↑(2*I.R c : ℕ) ≤ G.edist c v.val :=
    le_of_not_gt (fun h => outside (restrict_mem.mpr (inner_mem.mpr ⟨m,h⟩)))
  apply pass u v low high (run.core m).2.2
  obtain ⟨n,w,_,inside⟩ := (run.valid _ _ m).2
  have d := induced_length w S inside u.property v.property
  exact SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) d)

theorem Generated.replace (run : Generated I W P) (hc : c ∈ I.C)
    (gate : Gate I c) (sparse : SparseOrigins I W.key c) :
    ∃ J ≤ G, J.edgeSet.ncard ≤ 6*E*(I.region c).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  let S := I.region c
  obtain ⟨X,hx,small,hit⟩ := run.hubs hc gate sparse
  obtain ⟨J,sub,keep,cost⟩ := hub_residual (V := ↥S) (G.induce (S : Set V)) (restrictPairs S (P c))
    (restrictPairs S (innerPairs I P c)) X E hx small hit
  obtain ⟨L,le,lc,dist⟩ := lift_graph G S sub
  refine ⟨L,le,lc.trans (by rwa [Fintype.card_coe] at cost),?_⟩
  intro p hp
  obtain ⟨n,w,d,inside⟩ := (run.valid c p hp).2
  have l : p.1 ∈ S := by simpa only [w.first] using inside 0 (by omega)
  have r : p.2 ∈ S := by simpa only [w.last] using inside n le_rfl
  have paid := keep (⟨p.1,l⟩,⟨p.2,r⟩) (restrict_mem.mpr hp)
  rw [d]
  exact (dist ⟨_,l⟩ ⟨_,r⟩).trans (paid.le.trans (induced_length w S inside l r))
end Better.Balls
