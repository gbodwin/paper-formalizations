import Projection
import Ordering
import Passes
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}
variable {d : Rows n m} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {w : Fin m → ℝ≥0} {t : ℝ≥0} {r : ℚ}

def Refines {α : Type} (a b : α × ℕ) := a.1 = b.1 ∧ a.2 ≤ b.2

def measuredActive (d : Rows n m) (A : Ids m) (q b : ℕ) (r : ℚ) (h : q < m) :=
  let z := scale ⟨n,m,b,q,h⟩
  let p := Ports.product d q
  let c := build p d A
  let v := project p A c.1 q
  let o := order d A
  let u := loop d r b o.1 v.1.1 v.1.2.1 (q+1)
  let fee := (c.2+o.2+v.2+u.2)*arithmeticFee (16*z^2)
  (u.1.1,v.1.2.2+(fee+u.1.2))

set_option maxHeartbeats 1200000 in
theorem measuredActive_spec (hd : Represents d G w A b) (hall : ∀ x, x ∈ G.vertexSet)
    (hp : ∀ e ∈ A, 0 < d.cost e) (ha : A.Nonempty) (h : q < m) (r : ℚ) :
    Refines (measuredActive d A q b r h) (active d A q b r h) := by
  let D : Meter.Dim := ⟨n,m,b,q,h⟩
  let z := scale D
  let p := Ports.product d q
  let xs := p.records d A
  let v := p.prepare A xs q
  obtain ⟨hz,hn,hm,hq,hN,_⟩ := room D
  have hj := Ports.product_layout hd hall q
  obtain ⟨hv,_,_,hl⟩ := Ports.encode_spec hj ha hd hp
  obtain ⟨hb,hbc⟩ := build_spec p d A hm hN
  obtain ⟨ho,hoc⟩ := order_spec d A z (by omega) hm
  obtain ⟨he,hec⟩ := project_spec p A xs q hv (Rows.dimensions hd ha q) hl hm hq hN
  obtain ⟨hu,huc⟩ := loop_spec d r b (d.sorted A) v.1 v.2.1 hn hm
    (Rows.sorted_spec hd).2 (q+1) le_rfl
  have hc := add_le_add (add_le_add (add_le_add hbc hoc) hec) huc
  have hw := Nat.mul_le_mul_right (arithmeticFee (16*z^2)) hc
  unfold Refines measuredActive active
  dsimp only
  unfold v at hu
  unfold xs at hu he
  unfold p at hu he hb
  rw [hb,ho,he,hu]
  exact ⟨rfl,Nat.add_le_add_left (Nat.add_le_add_right hw _) _⟩

def measuredJob (d : Rows n m) (A : Ids m) (q b : ℕ) (r : ℚ) :=
  let z := if h : q < m then
             if A.Nonempty then measuredActive d A q b r h else (A,0)
           else (A,0)
  (z.1,initialCharge n m b q+z.2)

theorem measuredJob_spec (hd : Represents d G w A b) (hall : ∀ x, x ∈ G.vertexSet)
    (hp : ∀ e ∈ A, 0 < d.cost e) (q : ℕ) (r : ℚ) :
    Refines (measuredJob d A q b r) (job d A q b r) := by
  have h₀ := initial_bound n m b q
  unfold Refines measuredJob job
  split
  · rename_i h
    split
    · rename_i ha
      obtain ⟨hy,hw⟩ := measuredActive_spec hd hall hp ha h r
      exact ⟨hy,add_le_add h₀ hw⟩
    · exact ⟨rfl,add_le_add h₀ le_rfl⟩
  · exact ⟨rfl,add_le_add h₀ le_rfl⟩

end LightEFTSpanners.NativeWeighted.Layers.Tariff
