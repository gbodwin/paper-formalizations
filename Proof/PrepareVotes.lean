import IdLaw
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable
variable {d : Rows n m} {r : ℚ}
open Raw Raw.Binary CorrectedRuntime

open Tariff

structure Prepared (m q : ℕ) where
  seed : Ids m
  hosts : Fin (q+1) → Ids m
  rows : List (Fin m)
  cost : ℕ

def prepare (d : Rows n m) (A : Ids m) (q b : ℕ) (h : q < m) : Prepared m q :=
  let z := scale ⟨n,m,b,q,h⟩
  let p := Ports.product d q
  let c := build p d A
  let v := project p A c.1 q
  let o := order d A
  ⟨v.1.1,v.1.2.1,o.1,v.1.2.2+(c.2+o.2+v.2)*arithmeticFee (16*z^2)⟩

set_option maxHeartbeats 1400000 in
theorem prepare_spec :
    ∃ P : Polynomial ℕ, ∀ {n m q b : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)}
      {A : Ids m} {w : Fin m → ℝ≥0}, Represents d G w A b →
      (∀ x, x ∈ G.vertexSet) → (∀ e ∈ A, 0 < d.cost e) → A.Nonempty →
      ∀ h : q < m, let y := prepare d A q b h
      Cover G A y.seed q y.hosts ∧ Order w A y.rows ∧ y.rows.length ≤ m ∧
      (totalWeight w y.seed:ℝ) ≤ 6*(minimumPreserverWeight G w A q:ℝ) ∧
      y.cost ≤ P.eval (Meter.input n m b q) := by
  obtain ⟨p₀,hp₀⟩ := Ports.prepare_spec
  obtain ⟨P,hP⟩ := Meter.bound p₀
  refine ⟨P,?_⟩
  intro n m q b d G A w hd hall hp ha h
  let D : Meter.Dim := ⟨n,m,b,q,h⟩
  let z := scale D
  let p := Ports.product d q
  let xs := p.records d A
  obtain ⟨hz,_,hm,hq,hN,_⟩ := room D
  have hj := Ports.product_layout hd hall q
  obtain ⟨hv,hg,hw,hl⟩ := Ports.encode_spec hj ha hd hp
  have hdim := Rows.dimensions hd ha q
  obtain ⟨hc,hw',hcost⟩ := hp₀ hj ha hv hg hw hdim
  obtain ⟨hb,hbc⟩ := build_spec p d A hm hN
  obtain ⟨ho,hoc⟩ := order_spec d A z (by omega) hm
  obtain ⟨he,hec⟩ := project_spec p A xs q hv hdim hl hm hq hN
  have hs := add_le_add (add_le_add hbc hoc) hec
  have hh := Nat.mul_le_mul_right (arithmeticFee (16*z^2))
    (hs.trans (Nat.le_add_right _ ((q+1)*(m+1)*(64*z^4))))
  have hsize : Raw.Binary.size xs q 1 0 1 0 ≤ Meter.frontSize D := Ports.width_bound hj ha hd hp
  have hbnd := hcost.trans (Meter.monotone_eval p₀ hsize)
  unfold xs at he
  unfold p at he hb
  dsimp only [prepare]
  rw [hb,ho,he]
  exact ⟨hc,(Rows.sorted_spec hd).1,(Rows.sorted_spec hd).2,hw',
    (add_le_add hbnd (hh.trans (Nat.le_add_right _ (Meter.tests D)))).trans (hP D)⟩

end LightEFTSpanners.NativeWeighted.Layers.Sampler
