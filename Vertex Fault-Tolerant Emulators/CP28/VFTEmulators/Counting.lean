import VFTEmulators.Dispersion

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

theorem map_inj_on {I J : Type*} {S : Finset I} {g : I → J}
    (h : Set.InjOn g ↑S) {l r : List I}
    (hl : ∀ i ∈ l, i ∈ S) (hr : ∀ i ∈ r, i ∈ S)
    (eq : l.map g = r.map g) : l = r := by
  induction l generalizing r with
  | nil => simpa using eq.symm
  | cons i l ih =>
    cases r with
    | nil => simp at eq
    | cons j r =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      exact congrArg₂ List.cons (h (hl i (by simp)) (hr j (by simp)) a)
        (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (fun x hx => hr x (List.mem_cons_of_mem _ hx)) b)

variable {B V : Type*} [DecidableEq V] [DecidableEq B] [Fintype V]
  {k d f : ℕ} {G : Graph B} {π : B → V} {F : Sym2 B → Finset V}
  {P : Sym2 B → Fin k → Finset (Finset V)} {ρ : Sym2 B → ℕ}
  {takePath : List (Sym2 B) → Prop} {input : Graph V} {W : Sym2 V → ℝ≥0∞}
  {prefixH : Sym2 B → Graph V}

local notation "N" => Fintype.card V
local notation "M" => Fintype.card (V → Fin d)

def projectEdge (π : B → V) (e : Sym2 B) :=
  s(leftEnd π e,rightEnd π e)

theorem lemma_3_8 (c : Fin d) (record : GreedyRecord G π ρ F f k input W prefixH)
    (hw : Set.InjOn ρ ↑G) (cv : Covers G π ρ F P takePath)
    (Q : (V → Fin d) → Finset (List (Sym2 B)))
    (hq : ∀ w, ∀ p ∈ Q w, ∃ e x, Alternates (split G π c F P w) ρ k e x p) :
    (∀ p ∈ univ.biUnion Q, SALAD G π ρ F k takePath p) ∧
      d^(k+1) * (∑ w, (Q w).card) ≤ (univ.biUnion Q).card * M := by
  have good : ∀ p ∈ univ.biUnion Q, SALAD G π ρ F k takePath p := by
    intro p hp
    obtain ⟨w,_,m⟩ := mem_biUnion.mp hp
    obtain ⟨e,x,t⟩ := hq w p m
    have inside := (alternating_info t).2.2.2.1
    have live := (mem_filter.mp (surviving_support inside)).2
    have a : SALA G π ρ F k p :=
      ⟨⟨e,x,t.mono (filter_subset ..)⟩,surviving_simple record hw t,fun a ha =>
        disjoint_left.mpr (fun _ hv => clean_avoids (inside a ha) (live _ hv))⟩
    exact ⟨a,surviving_dispersed cv a inside⟩
  refine ⟨good,projection_mean c _ (support π) (fun p hp => (good p hp).1.2.1)
    Q id (fun _ _ _ _ _ eq => eq) ?_⟩
  intro w p hp
  obtain ⟨e,x,t⟩ := hq w p hp
  exact ⟨mem_biUnion.mpr ⟨w,mem_univ _,hp⟩,surviving_support (alternating_info t).2.2.2.1⟩

theorem lemma_3_3 [Fintype B] (c : Fin d) (hk : 0 < k) (hd : 4*f ≤ d)
    (h : CleanBounds G π F P f d) (hg : LoopFree G) (hw : Set.InjOn ρ ↑G)
    (buckets : 4*k*d*Fintype.card B ≤ G.card) (many : 4*N*d ≤ G.card)
    (record : GreedyRecord G π ρ F f k input W prefixH)
    (cv : Covers G π ρ F P takePath) (unique : Set.InjOn (projectEdge π) ↑G) :
    ∃ T : Finset (List (Sym2 V)), N*d^k ≤ T.card ∧
      ∀ t ∈ T, ∃ p, SALAD G π ρ F k takePath p ∧ p.map (projectEdge π) = t := by
  obtain ⟨Q,lower,inside⟩ := lemma_3_10 c hk hd h hg hw buckets many
  obtain ⟨good,upper⟩ := lemma_3_8 c record hw cv Q (fun w p hp => (inside w p hp).2.2)
  let A := univ.biUnion Q
  have bound : N*d^k ≤ A.card :=
    lower_from_expectation (Fintype.card_pos_iff.mpr ⟨fun _ : V => c⟩) upper lower
  have inc : ∀ p ∈ A, ∀ a ∈ p, a ∈ G := by
    intro p hp
    obtain ⟨e,x,t⟩ := (good p hp).1.1
    exact (alternating_info t).2.2.2.1
  have inj : Set.InjOn (List.map (projectEdge π)) ↑A :=
    fun _ a _ b => map_inj_on unique (inc _ a) (inc _ b)
  refine ⟨A.image (List.map (projectEdge π)),by rw [card_image_of_injOn inj]; exact bound,?_⟩
  intro t ht
  obtain ⟨p,hp,eq⟩ := mem_image.mp ht
  exact ⟨p,good p hp,eq⟩

end
end VFTEmulators
