import Unlayered.RoundPrices
import Unlayered.FullBounds
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Grid Product SimpleGraph
open scoped Classical
noncomputable section
variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)

def normal (v : ↥R.directions) : Functional R.directions v.val where
  A := v.val.1
  B := v.val.2
  support := by
    rw [R.match_vec v]
    exact (R.outerF (R.matching.symm v)).support

theorem quote (u v : ↥R.directions) : (R.normal u).score v.val =
    (R.outerF (R.matching.symm u)).score (R.vecO (R.matching.symm v)) := by
  simp only [Functional.score, Functional.form, normal, outerF]
  rw [R.match_vec u,R.match_vec v]

theorem z : ((R.config hn).m : ℝ)+1 = 4*(P.m : ℝ) := by
  exact_mod_cast R.connector_length hn

theorem price (a : (R.config hn).Demand) :
    (R.config hn).fee a = B (R.matching.symm a.2) := by
  rw [Config.fee,R.z hn]
  rfl

def separation (a : (R.config hn).Demand) : (R.config hn).Separation a R.d where
  outer := R.normal a.2
  inner := P.innerF ((R.config hn).label a)
  enough := by
    rw [R.price hn]
    linarith only [(R.size_B (R.matching.symm a.2)).1,R.small,
      Nat.cast_nonneg (α := ℝ) P.L,Nat.cast_nonneg (α := ℝ) R.d]
  upper := by
    intro b
    unfold Config.gain
    erw [R.price hn,R.quote a.2 b.2,R.z hn]
    exact R.compare_forward (R.matching.symm a.2) (R.matching.symm b.2)
  lower := by
    intro b
    unfold Config.gain
    erw [R.price hn,R.quote a.2 b.2,R.z hn]
    exact R.compare_backward (R.matching.symm a.2) (R.matching.symm b.2)

theorem properties : (R.config hn).Properties := by
  refine (R.config hn).properties ?_ (R.volume hn) R.rp P.rp R.re (dvd_mul_right 2 n)
    P.re P.he ?_ (fun a => (R.separation hn a).prices)
  · have := R.connector_length hn
    have := P.mp
    omega
  · intro a
    rw [R.connector_length hn]
    have hl : 16*P.m ≤ P.L := Nat.mul_le_mul_right _ P.large
    have h : P.L ≤ len P.hi ((R.config hn).label a) := by
      exact_mod_cast (R.amount ((R.config hn).label a)).1
    exact (Nat.mul_le_mul_right _ (by decide : 4 ≤ 16)).trans (hl.trans h)

theorem node_bounds :
    n*n ≤ Fintype.card (R.config hn).Node ∧
      Fintype.card (R.config hn).Node ≤ 4*(n*n*(P.w*P.h)) := by
  obtain ⟨hl,hu⟩ := (R.properties hn).vertices
  change n*(2*n)*(P.w*P.h) ≤ _ at hl
  change _ ≤ 2*(n*(2*n)*(P.w*P.h)) at hu
  exact ⟨((Nat.mul_le_mul_left n (show n ≤ 2*n by omega)).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos P.wp P.hp))).trans hl,hu.trans_eq (by ring)⟩

theorem copies (ht : 4*R.d*R.ro ≤ n) (a : (R.config hn).Demand) :
    2*R.d ≤ len (R.config hn).ho a := by
  obtain ⟨_,_,_,_,_,_,ha,_⟩ := spec (R.config hn).ho a
  have he : n ≤ 2*len (R.config hn).ho a * R.ro := by
    change (n : ℤ) ≤ 2*(len (R.config hn).ho a : ℤ) * R.ro at ha
    exact_mod_cast ha
  have hh := Nat.le_of_mul_le_mul_right (ht.trans he) R.rp
  omega

theorem budget {b : ℕ} (hb : 256*b < P.c)
    (H : SimpleGraph (R.config hn).Node)
    (hs : (edges H).card ≤ b*Fintype.card (R.config hn).Node) :
    2*(edges H).card < (R.config hn).mass := by
  have hd := (R.config hn).density (R.volume hn) R.rp P.rp R.re (dvd_mul_right 2 n) P.re P.he
  change Fintype.card (R.config hn).Node * (InnerGrid.W P.c).card ≤ _ at hd
  rw [InnerGrid.card] at hd
  have np : 0 < n := (Nat.mul_pos (by decide : 0 < 4) R.rp).trans_le hn
  have hv := (Nat.mul_pos np np).trans_le (R.node_bounds hn).1
  have hlt := Nat.mul_lt_mul_of_pos_left hb hv
  linarith only [hd,hs,hlt]

theorem gap {b : ℕ} (hb : 256*b < P.c) (ht : 4*R.d*R.ro ≤ n)
    (H : SimpleGraph (R.config hn).Node) (hH : H ≤ (R.config hn).product)
    (hs : (edges H).card ≤ b*Fintype.card (R.config hn).Node) :
    ∃ p ∈ (R.config hn).demands, (R.config hn).product.Reachable p.1 p.2 ∧
      (R.config hn).product.edist p.1 p.2 + R.d ≤ H.edist p.1 p.2 :=
  (R.config hn).lower (R.copies hn ht) (fun a => ⟨(R.separation hn a).prices⟩)
    H hH (R.budget hn hb H hs)

end
end Unlayered.Round.Setup
