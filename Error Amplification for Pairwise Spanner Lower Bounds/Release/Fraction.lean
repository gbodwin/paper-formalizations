import TokenProof.Bounds
import Detail.Layers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset SimpleGraph Amplification Amplification.Product Extension TokenProof
open scoped Classical
namespace Release
noncomputable section

/-- B983–1011. Every positive loss tolerance works. C absorbs the
coverage constant, and both edge counts refer to one layer. -/
theorem tolerance (C : ℕ) (hc : 0 < C) (d : ℝ) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ x p h g : ℕ, 0 < g → x*g ≤ C*h*p →
      (h : ℝ) ≤ e*g → (x : ℝ) ≤ d*p := by
  have cp : (0:ℝ) < C := by exact_mod_cast hc
  refine ⟨d/C, div_pos hd cp, ?_⟩
  intro x p h g hg bound small
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < g by exact_mod_cast hg)
  calc
    _ ≤ (C:ℝ)*h*p := by exact_mod_cast bound
    _ ≤ (C:ℝ)*(d/C*g)*p := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left small cp.le) (by positivity)
    _ = _ := by field_simp

/-- Original disjoint ownership implication for distinct demands. An owner
block has b positions. Positive coverage gives g ≤ C p b even if only
a fraction of the layer is assigned. The proof never equates cβp with g. -/
theorem assigned {P E B : Type} [Fintype P] [Fintype B] [Nonempty B]
    (owner : P × B ↪ E) (H : Finset E) (safe : Finset P)
    (retained : ∀ p ∈ safe, ∀ b, owner (p,b) ∈ H)
    {g C : ℕ} (cover : g ≤ C*(Fintype.card P * Fintype.card B)) :
    safe.card*g ≤ C*H.card*Fintype.card P := by
  have size : (safe ×ˢ (univ : Finset B)).card ≤ H.card :=
    card_le_card_of_injOn owner (fun z hz => retained _ (mem_product.mp hz).1 _) owner.injective.injOn
  rw [card_product,card_univ] at size
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := B))
  calc
    _ ≤ safe.card*(C*(Fintype.card P * Fintype.card B))*Fintype.card B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cover)
    _ = C*(safe.card*Fintype.card B)*Fintype.card P*Fintype.card B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size))

variable {V R B : Type} {G : SimpleGraph V} {T : Finset V} {a h k : ℕ}
   {f g : R → T} (P : Plan f g a h k) (D : Ownership G f g B)
   (hk : 0 < k) (i : Fin k) (H : SimpleGraph (Node T k))

def completeAt (G : SimpleGraph V) (i : Fin k) (H : SimpleGraph (Node T k))
    (q : Node T k × Node T k) : Prop :=
  ∀ e, LayerEdge i e → Requires (graph G T k) q.1 q.2 e → e ∈ H.edgeSet

def kept := (univ : Finset (UnitToken T a h k)).filter
  (fun z => completeAt G i H (demand P hk z))

variable [Fintype V] [Fintype B]
include D

/-- Charge only tokens whose demand misses no required edge in this
layer. All edges counted on the right are retained in that layer. -/
theorem retained :
    (kept P hk i H (G := G)).card * Fintype.card B ≤
      load h (k+k-1)*((H.edgeFinset.filter (LayerEdge i)).card*2) := by
  let A := kept P hk i H (G := G)
  let c (q : UnitToken T a h k × B) := charge P D i q.1 q.2
  let S := A ×ˢ (univ : Finset B)
  have sub : S.image c ⊆ H.edgeFinset.filter (LayerEdge i) ×ˢ (univ : Finset Bool) := by
    intro y hy
    obtain ⟨⟨z,b⟩,hz,rfl⟩ := mem_image.mp hy
    have full : completeAt G i H (demand P hk z) :=
      (mem_filter.mp (mem_product.mp hz).1).2
    have hr (j : Fin k) : G.Reachable (vec z.1 j) (vec (terminal P z) j) :=
      (base P D z j b).1
    have req := lifted_required hk hr i (base P D z i b)
    exact mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_edgeFinset.mpr (full _ (layer_map i _) req),layer_map i _⟩,mem_univ _⟩
  have ub := card_le_card sub
  rw [card_product,card_univ,Fintype.card_bool] at ub
  apply le_trans _ (Nat.mul_le_mul_left _ ub)
  change A.card * Fintype.card B ≤ _
  rw [← card_univ,← card_product]
  apply card_le_mul_card_image
  intro y _
  apply le_trans _ (congestion P D (fun _ => i) y)
  apply card_le_card
  intro x hx
  exact TokenProof.mem.mpr (mem_filter.mp hx).2

variable [Nonempty B]

/-- Normalization with the concrete size bound available in TokenProof.build.
The denominator n may count tokens, or distinct pairs when the indicated
lower bound is available. -/
theorem relative
    (size : G.edgeFinset.card ≤ 9*(T.card*a)*Fintype.card B)
    {n : ℕ} (mass : a*T.card^k ≤ n) :
    (kept P hk i H (G := G)).card *
        ((graph G T k).edgeFinset.filter (LayerEdge i)).card ≤
      (18*load h (k+k-1))*(H.edgeFinset.filter (LayerEdge i)).card*n := by
  let L := load h (k+k-1)
  let E := (H.edgeFinset.filter (LayerEdge i)).card
  let x := (kept P hk i H (G := G)).card
  let b := Fintype.card B
  have cov : ((graph G T k).edgeFinset.filter (LayerEdge i)).card ≤ 9*n*b := by
    rw [Detail.edges_exact]
    calc
      _ ≤ T.card^(k-1)*(9*(T.card*a)*b) := Nat.mul_le_mul_left _ size
      _ = 9*(a*T.card^k)*b := by rw [power hk]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ mass)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := B))
  calc
    _ ≤ x*(9*n*b)*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cov)
    _ = (x*b)*(9*n*b) := by ring
    _ ≤ (L*(E*2))*(9*n*b) := Nat.mul_le_mul_right _ (retained P D hk i H)
    _ = (18*L)*E*n*b := by ring

/-- The full repeated-record plan. A token is counted with its multiplicity. -/
theorem indexed
    (size : G.edgeFinset.card ≤ 9*(T.card*a)*Fintype.card B) :
    (kept P hk i H (G := G)).card *
        ((graph G T k).edgeFinset.filter (LayerEdge i)).card ≤
      (18*load h (k+k-1))*(H.edgeFinset.filter (LayerEdge i)).card*
        Fintype.card (UnitToken T a h k) := by
  apply relative P D hk i H size
  simp only [UnitToken,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [mul_comm a]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (TokenProof.pos h k))

/-- Distinct unpadded demand set, with records indexed by ordered pairs.
This does not identify duplicate endpoints with distinct records. -/
theorem set_bound
    (simple : Function.Injective (fun r => (f r,g r)))
    (size : G.edgeFinset.card ≤ 9*(T.card*a)*Fintype.card B) :
    ((requests P hk).filter (completeAt G i H)).card *
        ((graph G T k).edgeFinset.filter (LayerEdge i)).card ≤
      (18*load h (k+k-1))*(H.edgeFinset.filter (LayerEdge i)).card*
        (requests P hk).card := by
  have sub : (requests P hk).filter (completeAt G i H) ⊆
      (kept P hk i H (G := G)).image (demand P hk) := by
    intro y hy
    obtain ⟨m,hc⟩ := mem_filter.mp hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩
  exact (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_image_le)).trans
    (relative P D hk i H size (TokenProof.distinct P hk simple))

omit D [Fintype V] [Nonempty B] [Fintype B] in
theorem base_size {u m a b e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (edges : e ≤ 2*m+u) (owned : m ≤ 4*(u*a)*b) :
    e ≤ 9*(u*a)*b := by
  have hu : u ≤ u*a*b :=
    (Nat.le_mul_of_pos_right u ha).trans (Nat.le_mul_of_pos_right _ hb)
  rw [mul_assoc 4] at owned
  rw [mul_assoc 9]
  omega


/- Single choice of e for a fixed tolerance d, depth k and balancing h.
The choice precedes every input graph, token plan, layer and retained graph. -/
omit D [Fintype V] [Nonempty B] [Fintype B] in
theorem uniform (h k : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧
    ∀ {V R B : Type} [Fintype V] [Fintype B] [Nonempty B]
      {G : SimpleGraph V} {T : Finset V} {a : ℕ} {f g : R → T}
      (P : Plan f g a h k) (_ : Ownership G f g B)
      (hk : 0 < k) (i : Fin k) (H : SimpleGraph (Node T k)),
      G.edgeFinset.card ≤ 9*(T.card*a)*Fintype.card B →
      0 < ((graph G T k).edgeFinset.filter (LayerEdge i)).card →
      ((H.edgeFinset.filter (LayerEdge i)).card : ℝ) ≤
        e*((graph G T k).edgeFinset.filter (LayerEdge i)).card →
      ((kept P hk i H (G := G)).card : ℝ) ≤ d*Fintype.card (UnitToken T a h k) ∧
      (Function.Injective (fun r => (f r,g r)) →
        (((requests P hk).filter (completeAt G i H)).card : ℝ) ≤ d*(requests P hk).card) := by
  obtain ⟨e,he,bound⟩ := tolerance (18*load h (k+k-1))
    (Nat.mul_pos (by decide) (TokenProof.pos h _)) d hd
  refine ⟨e,he,?_⟩
  intro V R B instV instB nonempty G T a f g P D hk i H size full small
  exact ⟨bound _ _ _ _ full (indexed P D hk i H size) small,
    fun simple => bound _ _ _ _ full (set_bound P D hk i H simple size) small⟩

end
end Release
