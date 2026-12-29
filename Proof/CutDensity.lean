import LightEFTSpanners.CorrectedCloudPaddingLowerBound
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Turn an arbitrary graph of girth greater than 2k into a connected graph
of girth at least 2k+2 on exactly the same vertices, retaining half its edges. -/
namespace LightEFTSpanners.Density
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V]

def LongCycles (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → b ≤ p.length

noncomputable def crosses (e : Sym2 V) (c : V → Bool) : ℕ :=
  if (e.map c).IsDiag then 0 else 1

noncomputable def toggle (x : V) (c : V → Bool) : V → Bool :=
  fun z => if z=x then !(c z) else c z

theorem crossing_sum (e : Sym2 V) (he : ¬e.IsDiag) :
    2 * ∑ c : V → Bool, crosses e c = Fintype.card (V → Bool) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : y ≠ x := fun h => he (by simp [h])
    have inv : Function.Involutive (toggle x) := by
      intro c; funext z; by_cases h : z=x <;> simp [toggle,h]
    have hswap : ∑ c : V → Bool, crosses s(x,y) (toggle x c) =
        ∑ c : V → Bool, crosses s(x,y) c :=
      Equiv.sum_comp inv.toPerm (crosses s(x,y))
    have hpair (c : V → Bool) : crosses s(x,y) (toggle x c) + crosses s(x,y) c = 1 := by
      cases hx : c x <;> cases hy : c y <;> simp [crosses,toggle,hxy,hx,hy]
    rw [two_mul]
    calc
      _ = ∑ c : V → Bool, (crosses s(x,y) (toggle x c) + crosses s(x,y) c) := by
        rw [sum_add_distrib,hswap]
      _ = _ := by simp [hpair]

theorem half_cut (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Nonempty (H.Coloring Bool) ∧
      G.edgeFinset.card ≤ 2*H.edgeFinset.card := by
  let score := fun c : V → Bool => ∑ e ∈ G.edgeFinset, crosses e c
  obtain ⟨c,_,hc⟩ := exists_max_image (univ : Finset (V → Bool)) score univ_nonempty
  have h : Fintype.card (V → Bool) * G.edgeFinset.card ≤
      Fintype.card (V → Bool) * (2*score c) := by
    calc
      _ = ∑ _e ∈ G.edgeFinset, Fintype.card (V → Bool) := by simp [mul_comm]
      _ = ∑ e ∈ G.edgeFinset, 2 * ∑ d : V → Bool, crosses e d :=
        sum_congr rfl (fun e he => (crossing_sum e
          (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))).symm)
      _ = ∑ d : V → Bool, 2*score d := by
        unfold score; simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ ∑ _d : V → Bool, 2*score c :=
        sum_le_sum (fun d hd => Nat.mul_le_mul_left _ (hc d hd))
      _ = _ := by simp
  let H := G.deleteEdges {e | (e.map c).IsDiag}
  have hc' : H.edgeFinset = G.edgeFinset.filter (fun e => ¬(e.map c).IsDiag) := by
    ext e
    simp [H,mem_edgeFinset]
  have hscore : score c = H.edgeFinset.card := by
    rw [hc']
    let P := fun e : Sym2 V => ¬ (e.map c).IsDiag
    calc
      _ = ∑ e ∈ G.edgeFinset.filter P, (1:ℕ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro e _
        by_cases h' : (e.map c).IsDiag <;> simp [crosses,h']
      _ = _ := by simp [P]
  have col : H.Coloring Bool := Coloring.mk c (by
    intro x y hxy
    have hy := hxy.2
    simpa [hxy.1.ne] using hy)
  rw [hscore] at h
  refine ⟨H,deleteEdges_le _,⟨col⟩,?_⟩
  have hs := Nat.le_of_mul_le_mul_left h (by positivity)
  convert hs using 3
  congr 1
  exact Subsingleton.elim _ _

omit [Fintype V] in
theorem join_components {G : SimpleGraph V} {b : ℕ} (hg : LongCycles G b)
    {x y : V} (h : ¬ G.Reachable x y) : LongCycles (G ⊔ edge x y) b := by
  intro v p hp
  have hb : (G ⊔ edge x y).IsBridge s(x,y) := isBridge_sup_edge.mpr (IsBridge.of_not_reachable h)
  have hall : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have hh := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at hh
    apply hh.resolve_right
    intro he'
    have eq : e = s(x,y) := edgeSet_edge_subset he'
    exact hb.notMem_edges_of_isCycle hp (eq ▸ he)
  simpa using hg v (p.transfer G hall) (hp.transfer hall)

theorem connect [Nonempty V] (G : SimpleGraph V) {b : ℕ} (hg : LongCycles G b) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.Connected ∧ LongCycles H b := by
  let S := {H : SimpleGraph V | G ≤ H ∧ LongCycles H b}
  obtain ⟨H,hH,hmax⟩ := Set.exists_max_image S (fun K => K.edgeFinset.card)
    (Set.toFinite S) ⟨G,le_rfl,hg⟩
  refine ⟨H,hH.1,?_,hH.2⟩
  constructor
  intro x y
  by_contra hn
  have hxy : x ≠ y := by rintro rfl; exact hn Reachable.rfl
  have hlt : H < H ⊔ edge x y := by
    refine lt_of_le_not_ge le_sup_left (fun h => hn (Adj.reachable (h ?_)))
    exact Or.inr ((adj_edge x y).mpr ⟨rfl,hxy⟩)
  have strict (A B : SimpleGraph V) (hab : A < B) : A.edgeFinset.card < B.edgeFinset.card :=
    card_lt_card (edgeFinset_strict_mono hab)
  exact (not_lt_of_ge (hmax _ ⟨hH.1.trans hlt.le,join_components hH.2 hn⟩))
    (strict _ _ hlt)

theorem connected_even_gain [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hg : LongCycles G (2*k+1)) :
    ∃ H : SimpleGraph V, H.Connected ∧ LongCycles H (2*k+2) ∧
      G.edgeFinset.card ≤ 2*H.edgeFinset.card := by
  obtain ⟨K,hKG,⟨c⟩,hsize⟩ := half_cut G
  have hk : LongCycles K (2*k+2) := by
    intro v p hp
    have h : 2*k+1 ≤ p.length := by simpa using hg v (p.mapLe hKG) (hp.mapLe hKG)
    obtain ⟨a,ha⟩ := (c.even_length_iff_congr p).mpr Iff.rfl
    omega
  obtain ⟨H,hKH,hc,hl⟩ := connect K hk
  exact ⟨H,hc,hl,hsize.trans (Nat.mul_le_mul_left _ (card_le_card (edgeFinset_mono hKH)))⟩

end LightEFTSpanners.Density
