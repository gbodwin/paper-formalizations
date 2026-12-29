import GreedyShortcuts.RawGeneralGreedy
namespace SamplePath
open GreedyShortcuts DirectedPaths KernelSamplingBalance Finset
open LinearDistancePreservers.ConsistentTiebreaking

def path (n : ℕ) (i j : Fin n) := decide (i.val+1 = j.val ∨ j.val+1 = i.val)
abbrev P (n : ℕ) := RawGraphGreedy.Graph (path n)

theorem step {n : ℕ} (i j : Fin n) : P n i j ↔ i.val+1 = j.val ∨ j.val+1 = i.val :=
  decide_eq_true_iff

theorem connected {n : ℕ} (i j : Fin n) : Reachable (P n) i j := by
  suffices ∀ k (a b : Fin n), a.val ≤ b.val+k → b.val ≤ a.val+k → Reachable (P n) a b from
    this n i j (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro a b ha hb
    have : a = b := by omega
    subst b
    exact reachable_refl _ _
  | succ k ih =>
    intro a b ha hb
    rcases lt_trichotomy a.val b.val with h|h|h
    · let u : Fin n := ⟨a.val+1,by omega⟩
      exact reachable_trans (reachable_edge ((step a u).mpr (.inl rfl)))
        (ih u b (by dsimp [u]; omega) (by dsimp [u]; omega))
    · obtain rfl := Fin.ext h
      exact reachable_refl _ _
    · let u : Fin n := ⟨b.val+1,by omega⟩
      exact reachable_trans (ih a u (by dsimp [u]; omega) (by dsimp [u]; omega))
        (reachable_edge ((step u b).mpr (.inr rfl)))

theorem span {n : ℕ} (i j : Fin n) : j.val ≤ i.val + hopDist (P n) i j := by
  have h : ∀ {a b : Fin n} (p : DWalk a b), Allowed (P n) p → b.val ≤ a.val + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a u b e q ih =>
      intro hp
      obtain ⟨he,hq⟩ := (allowed_cons _ _ _).mp hp
      have := (step a u).mp he
      have := ih hq
      rw [SimpleGraph.Walk.length_cons]
      omega
  rw [hopDist_eq _ (connected i j)]
  exact h _ (canonical_optimal _ _ _ (connected i j)).1

theorem kernel_connected {n : ℕ} (r : ℕ) :
    let D := RawKernelSamples.build (path n) r
    ∀ i j, Reachable (RawGraphGreedy.Graph D.adjacency) i j := by
  let S := RawKernelSamples.samples (FiniteReachabilityDP.hopTable (path n)) r
  let f : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  have hit : KernelDetours.Hits (P n) f r := by
    intro s t hr hd
    obtain ⟨v,hv,h⟩ := (RawKernelSamples.samples_spec (path n) r).1 s t hr hd
    have hm : v ∈ Set.range (S.orderEmbOfFin (k := S.card) rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    obtain ⟨a,rfl⟩ := hm
    exact ⟨a,h⟩
  intro D i j
  change Reachable (fun a b => D.adjacency a b = true) i j
  rw [D.graph_eq]
  exact KernelDetours.reachable_in_kernel hit (connected (f i) (f j))

theorem star_count {m n : ℕ} (edge : Fin m → Fin m → Bool) (b : ℕ)
    (hc : ∀ i j, Reachable (RawGraphGreedy.Graph edge) i j)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    m ≤ (DirectedMap.edges f (RawSCCGreedy.output edge b)).card + 1 := by
  let C := (ComputedSCC.build edge).model
  let J := DirectedMap.edges f (RawSCCGreedy.output edge b)
  by_cases hm : m = 0
  · omega
  let a := C.representative (C.project ⟨0,by omega⟩)
  have sub : univ.image f ⊆ insert (f a) (J.image Prod.fst) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    by_cases hv : v = a
    · simp [hv]
    apply mem_insert_of_mem
    apply mem_image.mpr
    refine ⟨(f v,f a),?_,rfl⟩
    apply mem_image.mpr
    refine ⟨(v,a),?_,rfl⟩
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,?_⟩),hv⟩
    dsimp [a]
    rw [C.project_of_mutual (hc v ⟨0,by omega⟩) (hc _ _)]
  have h := (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  rwa [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at h

theorem obstruction (n b : ℕ) (hn : 0 < n) :
    n ≤ (2*radius n b+2)*((RawGeneralGreedy.kernelOutput (path n) b).card+3) := by
  let r := radius n b
  let D := RawKernelSamples.build (path n) r
  let i : Fin n := ⟨0,hn⟩
  let j : Fin n := ⟨n-1,by omega⟩
  have h := D.model.map_hop_bound ∅ D.count (by omega)
    (fun a b _ => by simpa only [Fintype.card_fin] using hopDist_le_card (augment D.model.relation ∅) a b)
    (connected i j)
  have hem : augment (P n) (D.model.mapShortcuts ∅) = P n := by
    funext u v
    simp [augment,KernelLift.Kernel.mapShortcuts,DirectedMap.edges]
  change hopDist (augment (P n) (D.model.mapShortcuts ∅)) i j ≤ 2*(2*r)+(2*r+2)*D.count at h
  rw [hem] at h
  have hs := span i j
  change n-1 ≤ 0 + _ at hs
  have hc : D.count ≤ (RawGeneralGreedy.kernelOutput (path n) b).card+1 :=
    star_count D.adjacency b (kernel_connected r) _ D.model.injective
  have hm := Nat.mul_le_mul_left (2*r+2) hc
  change n ≤ (2*r+2)*_
  rw [Nat.mul_add _ _ 3]
  rw [Nat.mul_add _ _ 1] at hm
  omega
end SamplePath
