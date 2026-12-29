import TreeVote
import Accuracy
import Sharp13
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

variable {t : ℝ≥0} {r : ℚ} {a : ℕ} {e : Fin m} {U : Ids m}
attribute [local instance] Classical.propDecidable

theorem vote_component (hd : Represents d G w A b) (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ))
    (hc : Cover G A H q T) (i : Fin (q+1)) (hu : U ⊆ A \ H)
    (he : e ∈ A \ H) {x y : G.vertexSet} (hl : G.IsLink e x.val y.val)
    (ha : 0 < a) (S : Fin a → Ids m) :
    Sampler.vote d r b (T i) e U S = true ↔
    Sampler.vote d r b (tree G (T i) x) e U S = true := by
  have hB := (hc.subset i).trans hc.seed
  have hU := hu.trans sdiff_subset
  have heA := (mem_sdiff.mp he).1
  rw [Sampler.vote_iff hd hr ht heA hB hU ha,
      Sampler.vote_iff (B:=tree G (T i) x) hd hr ht heA ((filter_subset _ _).trans hB) hU ha]
  suffices Sampler.freq G w t (T i) e U S = Sampler.freq G w t (tree G (T i) x) e U S by rw [this]
  unfold Sampler.freq
  congr 1
  apply sum_congr rfl
  intro j _
  unfold Sampler.miss
  rw [same_test (w:=w) (t:=t) hc i (show S j ∩ U ⊆ A \ H from inter_subset_right.trans hu) he hl]

theorem allocated_price (hd : Represents d G w A b) (h : q < m)
    (k : Key (n*(m+2*q+1))) :
    Fits (16*Tariff.scale ⟨n,m,b,q,h⟩^2) (price (Ports.product d q) d A b k) :=
  (fits_price _ hd k).widen (bits_room ⟨n,m,b,q,h⟩).1

theorem active_accuracy (hd : Represents d G w A b) (hall : ∀ x, x ∈ G.vertexSet)
    (hp : ∀ e ∈ A, 0 < d.cost e) (ha : A.Nonempty) (h : q < m)
    (r : ℚ) (t : ℝ≥0) (f s : ℕ) :
    let y := prepare d A q b h
    let l := remaining y.rows y.seed
    let N := Sampler.size n m
    let a := Sampler.reps N s
    let u := Sampler.bits N m q a l.length f s
    let dec := Sampler.unpack m q a l.length u f
    Meets G w A q y ∧
    (Sampler.random m q a l.length u).prob (fun x => dec.ok x ≠ true ∨
      ¬Accurate G w t d r b f a y.hosts l (dec.value x)) ≤ ((N:ℝ)^s)⁻¹ := by
  obtain ⟨_,hP⟩ := prepare_spec
  have hy := (hP hd hall hp ha h).1
  exact ⟨hy,simultaneous _ ((List.length_filter_le _ _).trans hy.length) h⟩

end LightEFTSpanners.NativeWeighted.Layers.Exact
