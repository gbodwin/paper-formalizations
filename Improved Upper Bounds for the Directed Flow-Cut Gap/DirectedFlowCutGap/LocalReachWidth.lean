import DirectedFlowCutGap.CrossingAntichain

/-! Bound crossing counts by the width of strict successors, separately
at each source. Unrelated regions may have arbitrarily many vertices. -/
namespace DirectedFlowCutGap.LocalReachWidth
open ProtectedForest (Goes widen)
open ForbiddenReach (keep)
open ForbiddenComponents (paths same compose idempotent)
open ForbiddenReduction (reduce reduce_spec)
open ForbiddenCrossings (crossing classes count)
open CrossingAntichain (actual rep different antichain)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge)

variable {n : ℕ} {A : Adjacency n} {B : Finset (Edge n)} {d : ℕ}

def Strict (F : Digraph (Fin n)) (s t : Fin n) := Goes F s t ∧ ¬ Goes F t s

def Width (F : Digraph (Fin n)) (d : ℕ) : Prop :=
  ∀ s (S : Finset (Fin n)), (∀ t ∈ S, Strict F s t) →
    (∀ t ∈ S, ∀ u ∈ S, t ≠ u → ¬ Goes F t u) → S.card ≤ d

noncomputable section
open Classical

def group (A : Adjacency n) (B : Finset (Edge n)) (s : Fin n) :=
  (crossing A B).filter fun e => rep A B e.1 = s

theorem successor {s : Fin n} {e : Edge n} (member : e ∈ group A B s) :
    Strict (keep (graph A) B) s e.2 := by
  obtain ⟨he,rfl⟩ := Finset.mem_filter.mp member
  let F := keep (graph A) (reduce A B)
  have step : Goes F e.1 e.2 := ⟨.cons (actual he) (.refl _)⟩
  obtain ⟨sub,cover⟩ := reduce_spec A B
  refine ⟨widen (sub.trans Finset.inter_subset_left)
    (compose (paths F e.1).2 step),fun back => different he ?_⟩
  exact same step (compose (ForbiddenComponents.reroute cover back) (paths F e.1).2)

theorem per_class (thin : Width (keep (graph A) B) d) (s : Fin n) :
    (group A B s).card ≤ d := by
  let S := group A B s
  have distinct : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ¬ Goes (keep (graph A) B) e.2 f.2 := by
    intro e he f hf ne
    obtain ⟨eok,eroot⟩ := Finset.mem_filter.mp he
    obtain ⟨fok,froot⟩ := Finset.mem_filter.mp hf
    exact antichain eok fok ne (eroot.trans froot.symm)
  have inj : Set.InjOn Prod.snd (S : Set (Edge n)) := by
    intro e he f hf eq
    by_contra ne
    apply distinct e he f hf ne
    change e.2 = f.2 at eq
    rw [eq]
    exact ⟨.refl _⟩
  rw [← Finset.card_image_of_injOn inj]
  apply thin s
  · intro t ht
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    exact successor he
  · intro t ht u hu ne
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
    exact distinct e he f hf (fun eq => ne (congrArg Prod.snd eq))

theorem crossings (thin : Width (keep (graph A) B) d) :
    (crossing A B).card ≤ d * classes A B := by
  let S := Finset.univ.filter fun s => s = rep A B s
  have sub : crossing A B ⊆ S.biUnion (group A B) := by
    intro e he
    refine Finset.mem_biUnion.mpr ⟨rep A B e.1,?_,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(idempotent _ _).symm⟩
  calc
    _ ≤ _ := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ S, d := Finset.sum_le_sum fun s _ => per_class thin s
    _ = d * classes A B := by rw [Finset.sum_const,smul_eq_mul,mul_comm]; rfl

theorem bound (thin : Width (keep (graph A) B) d) (two : 2 ≤ d) :
    (reduce A B).card ≤ d*n := by
  have size : classes A B ≤ n := by
    unfold classes
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have less := crossings thin
  have result := count A B
  have comparison := Nat.mul_le_mul_right (n - classes A B) two
  rw [Nat.mul_sub, Nat.mul_sub] at comparison
  have monotone := Nat.mul_le_mul_left d size
  omega

end
end DirectedFlowCutGap.LocalReachWidth
