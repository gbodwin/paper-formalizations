import VFTEmulators.FirstCounting
namespace VFTEmulators.Selective
open Finset Live Length VFTEmulators.Inter Chrono
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k d : ℕ}
  (X : Input V) (f : ℕ) (hd : 0 < d)
local notation "N" => Fintype.card V

theorem counting (hk : 0 < k) (df : 4*f ≤ d) (book : Finset (Target V)) (r τ : ℕ)
    (pos : 0 < τ) (lim : 4*k ≤ τ) (big : 16*k*k*r ≤ τ) :
    let b := 32*k*d
    ∃ E : Finset (Length.Tape V d k), 2^r * E.card ≤ k*book.card*Fintype.card (Length.Tape V d k) ∧
      ∀ t ∉ E, let D := buckets X f b hd t
        (∀ e ∈ D.G, ∀ i : Fin k, (projectEdge D.π e,psi D τ i.val e) ∈ book) →
        16*k*d*N ≤ (span X f b hd t).card →
        ∃ T : Finset (Word (BucketV b (state X f b hd t X.order).1)), N*d^k ≤ T.card ∧
          ∀ p ∈ T, SALA D.G D.π D.rank D.F k p ∧
            ∃ uv, endsAt D.G D.π p uv ∧ p ∈ chosen D τ k uv := by
  intro b
  refine ⟨_,simultaneous X f b hd book r k,?_⟩
  intro t good D code dense
  have real : Realizes X f b hd t D := realized X f b hd t
  have ok := first_online τ D real book r good code pos lim big
  apply first_count D τ (liftRecord real) hk hd df ok
  · rw [real.size]
    exact bucket_bound b _ (VFTEmulators.Inter.nodup X f b hd t)
  rwa [real.size]
end
end VFTEmulators.Selective
