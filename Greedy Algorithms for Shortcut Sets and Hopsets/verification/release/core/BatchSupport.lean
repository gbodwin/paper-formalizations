import BatchGraph
set_option synthInstance.maxSize 512
namespace GreedyShortcuts.Batch
open Finset DirectedPaths GraphGreedy
open LinearDistancePreservers.ConsistentTiebreaking
variable {k : ℕ}
abbrev Pair (k : ℕ) := Node k × Node k
abbrev State (k : ℕ) := Finset (Pair k)
def live (k m : ℕ) := (univ : Finset (Src k)).filter (fun s => group s < m)
def rectangle (X : Finset (Src k)) (B : Finset Bool) : State k :=
  (X ×ˢ B).image (fun p => (src p.1, dst k p.2))
def allPairs (k m : ℕ) := rectangle (live k m) univ
noncomputable def price (H : State k) (e : Pair k) :=
  contribution (beta k) (hopDist (augment (graph k) H) e.1 e.2)

theorem live_count (m : ℕ) (hm : m ≤ k) : (live k m).card = 2^m-1 := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  by_cases h : 2^m-1 < 2^k-1
  · let t : Src k := ⟨2^m-1,h⟩
    have he : live k m = Iio t := by
      ext s
      simp [live,near,Fin.lt_def,t]
    rw [he,Fin.card_Iio]
  · have he : live k m = univ := by
      ext s
      simp only [live,mem_filter,mem_univ,true_and,near]
      have hs : s.val < 2^k-1 := s.isLt
      simp [show s.val < 2^m-1 by omega]
    rw [he,card_fin]
    omega

theorem rect_count (X : Finset (Src k)) (B : Finset Bool) :
    (rectangle X B).card = X.card * B.card := by
  rw [rectangle,card_image_of_injective,card_product]
  rintro ⟨s,b⟩ ⟨t,c⟩
  simp [src,dst,col]

theorem rect_legal (X : Finset (Src k)) (B : Finset Bool) :
    rectangle X B ⊆ candidates (graph k) := by
  intro e he
  obtain ⟨⟨s,b⟩,_,rfl⟩ := mem_image.mp he
  exact pair_mem s b

theorem old_price (s : Src k) (b : Bool) : hopDist (graph k) (src s) (dst k b) = endRank k := by
  have h := rank_dist ((mem_candidates _ _).mp (pair_mem s b)).2
  change 0 + hopDist (graph k) (src s) (dst k b) = 4 + arm k at h
  unfold endRank
  omega

def misses (x : Node k) (s : Src k) (b : Bool) :=
  tag x ≠ .inl (group s) ∧ tag x ≠ .inr b

theorem unhit (H : State k) (hH : H ⊆ candidates (graph k)) (s : Src k) (b : Bool)
    (hf : ∀ e ∈ H, misses e.2 s b) : price H (src s,dst k b) = endRank k := by
  let A := augment (graph k) H
  have key {x : Node k} (p : DWalk x (dst k b)) (hp : Allowed A p)
      (hx : Reachable (graph k) (src s) x) : Allowed (graph k) p := by
    generalize hy : dst k b = y at p hp
    induction p with
    | nil => simp
    | @cons x z y a p ih =>
      obtain ⟨h1,h2⟩ := (allowed_cons _ a p).mp hp
      have ht : Reachable (graph k) x z :=
        (reachable_augment_iff _ _ hH x z).mp (reachable_edge h1)
      have hr := reachable_trans hx ht
      refine (allowed_cons _ a p).mpr ⟨?_,ih hr hy h2⟩
      rcases h1 with h|h
      · exact h
      have hh : Reachable (graph k) z (dst k b) := by
        rw [hy]
        exact (reachable_augment_iff _ _ hH z y).mp ⟨p,h2⟩
      obtain ⟨u,hu⟩ := hr
      obtain ⟨v,hv⟩ := hh
      have hL : ok (.inl (group s)) (tag z) := (graph_walk _ hu).2
      have hR : ok (tag z) (.inr b) := (graph_walk _ hv).2
      have hm : tag z ≠ .inl (group s) ∧ tag z ≠ .inr b := hf _ h
      cases htz : tag z <;> simp [htz,ok] at hL hR hm <;> grind
  have hr := reachable_augment (graph k) H ((mem_candidates _ _).mp (pair_mem s b)).2
  have h0 := (canonical_optimal _ _ _ hr).1
  have he : hopDist A (src s) (dst k b) = endRank k := by
    rw [hopDist_eq _ hr]
    have h := (graph_walk _ (key _ h0 (reachable_refl _ _))).1
    change 0 + (canonical A (src s) (dst k b) hr).length = 4 + arm k at h
    rw [Nat.zero_add,Nat.add_comm 4 (arm k)] at h
    exact h
  change contribution (beta k) (hopDist A _ _) = _
  rw [he]
  simp [contribution,beta,endRank]

theorem survives (H : State k) (hH : H ⊆ candidates (graph k))
    (X : Finset (Src k)) (B : Finset Bool)
    (hf : ∀ s ∈ X, ∀ b ∈ B, ∀ e ∈ H, misses e.2 s b) :
    X.card * B.card * endRank k ≤ potential (graph k) (beta k) H := by
  have eq : (∑ e ∈ rectangle X B, price H e) = X.card*B.card*endRank k := by
    rw [← rect_count,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro e he
    obtain ⟨⟨s,b⟩,hp,rfl⟩ := mem_image.mp he
    exact unhit H hH s b (hf s (mem_product.mp hp).1 b (mem_product.mp hp).2)
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg (rect_legal _ _) (by intros; omega)
end GreedyShortcuts.Batch
