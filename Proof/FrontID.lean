import ExactBudget
import Forests
namespace LightEFTSpanners.NativeWeighted.Layers.Exact
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m N q b f : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
variable {w : Fin m → ℝ≥0} {A H B : Ids m} {d : Rows n m} {T : Fin (q+1) → Ids m}

open Tariff

def prepare (d : Rows n m) (A : Ids m) (q b : ℕ) (h : q < m) : Sampler.Prepared m q :=
  let D : Meter.Dim := ⟨n,m,b,q,h⟩
  let z := scale D
  let p := Ports.product d q
  let c := makeRows p d A b
  let v := project p A c.1 q
  let o := order d A
  let y := pruned d (Meter.bits D) v.1.2.1
  ⟨v.1.1,y.1,o.1,v.1.2.2+(c.2+o.2+v.2)*arithmeticFee (16*z^2) +
      (initTiny D + y.2 + (16*(q+1)*(m+1))*arithmeticFee (Sampler.register (Meter.bits D)))⟩

structure Meets (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0)
    (A : Ids m) (q : ℕ) (y : Sampler.Prepared m q) : Prop where
  cover : Cover G A y.seed q y.hosts
  sorted : Order w A y.rows
  length : y.rows.length ≤ m
  seed : IsConnectivityPreserver G A y.seed q
  cost : (totalWeight w y.seed:ℝ) ≤ 2*(minimumPreserverWeight G w A q:ℝ)
  span : Connects G A q y.hosts
  forest : ∀ i, NativeForest G (y.hosts i)

set_option maxHeartbeats 1800000 in
theorem prepare_spec :
    ∃ P : Polynomial ℕ, ∀ {n m q b : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → A.Nonempty →
      ∀ h : q < m, let y := prepare d A q b h
      Meets G w A q y ∧ y.cost ≤ P.eval (Meter.input n m b q) := by
  obtain ⟨p₀,hp₀⟩ := sharp_seed
  obtain ⟨P,hP⟩ := Exact.bound p₀
  refine ⟨P,?_⟩
  intro n m q b d G A w hd hall hp ha h
  let D : Meter.Dim := ⟨n,m,b,q,h⟩
  let z := scale D
  let p := Ports.product d q
  let xs := records p d A b
  obtain ⟨hz,_,hm,hq,hN,_⟩ := room D
  have hj := Ports.product_layout hd hall q
  obtain ⟨hv,hg,hw,hi,hl⟩ := encode_spec hj hd hp
  have hdim := Rows.dimensions hd ha q
  obtain ⟨hc,hseed,hw',hcost⟩ := hp₀ hj hd hv hg hw hi hdim
  have hconn := all_components hv hj hg hdim
  have hn' : n+1 ≤ Meter.bits D := by unfold Meter.bits Meter.input D;dsimp;omega
  have hm' : m+1 ≤ Meter.bits D := by unfold Meter.bits Meter.input D;dsimp;omega
  obtain ⟨hcov,hspan,hforest,htrim⟩ := pruned_spec hd hc hconn hn' hm'
  obtain ⟨hb,hbc⟩ := makeRows_spec (b:=b) p d A hm hN
  obtain ⟨ho,hoc⟩ := order_spec d A z (by omega) hm
  obtain ⟨he,hec⟩ := project_spec p A xs q hv hdim hl hm hq hN
  have hs := add_le_add (add_le_add hbc hoc) hec
  have hh := Nat.mul_le_mul_right (arithmeticFee (16*z^2))
    (hs.trans (Nat.le_add_right _ ((q+1)*(m+1)*(64*z^4))))
  have hsize : Raw.Binary.size xs q 1 0 1 0 ≤ front D := by
    apply le_trans (width_bound hj hd hp)
    unfold front Meter.frontSize Meter.lifted D
    dsimp only
    omega
  have hbnd := hcost.trans (Meter.monotone_eval p₀ hsize)
  unfold xs at he
  unfold p at he hb
  dsimp only [prepare]
  rw [hb,ho,he]
  refine ⟨⟨hcov,(Rows.sorted_spec hd).1,(Rows.sorted_spec hd).2,hseed,hw',hspan,hforest⟩,?_⟩
  apply le_trans _ (hP D)
  exact add_le_add (add_le_add hbnd (hh.trans (Nat.le_add_right _ (Meter.tests D))))
    (add_le_add (add_le_add le_rfl htrim) le_rfl)

end LightEFTSpanners.NativeWeighted.Layers.Exact
