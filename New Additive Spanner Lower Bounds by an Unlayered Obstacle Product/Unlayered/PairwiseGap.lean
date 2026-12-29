import Unlayered.OuterEstimates
namespace Unlayered.Pairwise.Param
open Grid Product SimpleGraph
open scoped Classical
noncomputable section
variable (P : Param) {n : ℕ} (hn : 4*P.A ≤ n)

theorem match_vec (v : ↥P.directions) : v.val = P.vecO (P.matching.symm v) :=
  congrArg Subtype.val (P.matching.apply_symm_apply v).symm

def normal (v : ↥P.directions) : Functional P.directions v.val where
  A := 1
  B := 2 * P.index (P.matching.symm v)
  support := by
    have he := P.exposes (P.matching.symm v)
    rw [← P.match_vec v] at he
    exact he

theorem quote (u v : ↥P.directions) : (P.normal u).score v.val =
    (P.outerF (P.matching.symm u)).score (P.vecO (P.matching.symm v)) := by
  simp only [Functional.score, Functional.form, normal, outerF]
  rw [P.match_vec u,P.match_vec v]

def separation (a : (P.config hn).Demand) : (P.config hn).Separation a P.t where
  outer := P.normal a.2
  inner := P.innerF ((P.config hn).label a)
  enough := by
    change (P.t : ℝ) ≤ P.B (P.matching.symm a.2)
    linarith only [(P.size_B (P.matching.symm a.2)).1,P.t_small,
      Nat.cast_nonneg (α := ℝ) P.L,Nat.cast_nonneg (α := ℝ) P.t]
  upper := by
    intro b
    change P.B (P.matching.symm a.2) * (P.normal a.2).score b.2.val + P.t ≤
      P.cost (P.matching.symm a.2) (P.matching.symm b.2) + ((P.m : ℝ)+1) ∨
      (len P.hi (P.matching.symm a.2) : ℝ) ≤ P.cost (P.matching.symm a.2) (P.matching.symm b.2)
    rw [P.quote a.2 b.2]
    exact P.compare_forward _ _
  lower := by
    intro b
    change P.cost (P.matching.symm a.2) (P.matching.symm b.2) + P.t ≤
      P.B (P.matching.symm a.2) * (P.normal a.2).score b.2.val + ((P.m : ℝ)+1)
    rw [P.quote a.2 b.2]
    exact P.compare_backward _ _

theorem even_A : 2 ∣ P.A := ⟨8*P.c*P.J^2,by unfold A; ring⟩
theorem volume : (P.config hn).outer.card*(P.config hn).m ≤ (P.config hn).iw*(P.config hn).ih := by
  change P.directions.card*P.m ≤ P.w*P.h
  rw [P.direction_count]
  exact P.slots

theorem node_bounds :
    n*n ≤ Fintype.card (P.config hn).Node ∧
      Fintype.card (P.config hn).Node ≤ 2*(n*n*(P.w*P.h)) := by
  obtain ⟨hl,hu⟩ := (P.config hn).size_bounds (P.volume hn)
  exact ⟨(Nat.le_mul_of_pos_right (n*n) (Nat.mul_pos P.wp P.hp)).trans hl,hu⟩

theorem copies (ht : 4*P.t*P.A ≤ n) (a : (P.config hn).Demand) :
    2*P.t ≤ len (P.config hn).ho a := by
  obtain ⟨_,_,_,_,_,_,ha,_⟩ := spec (P.config hn).ho a
  have he : n ≤ 2*len (P.config hn).ho a * P.A := by
    change (n : ℤ) ≤ 2*(len (P.config hn).ho a : ℤ) * P.A at ha
    exact_mod_cast ha
  have hh := Nat.le_of_mul_le_mul_right (ht.trans he) P.ap
  omega

theorem budget {b : ℕ} (hb : 256*b < P.c) (he : 2 ∣ n)
    (H : SimpleGraph (P.config hn).Node)
    (hs : (edges H).card ≤ b*Fintype.card (P.config hn).Node) :
    2*(edges H).card < (P.config hn).mass := by
  have hd := (P.config hn).density (P.volume hn) P.ap P.rp P.even_A he P.re P.he
  change Fintype.card (P.config hn).Node * (InnerGrid.W P.c).card ≤ _ at hd
  rw [InnerGrid.card] at hd
  have np : 0 < n := (Nat.mul_pos (by decide : 0 < 4) P.ap).trans_le hn
  have hv := (Nat.mul_pos np np).trans_le (P.node_bounds hn).1
  have hlt := Nat.mul_lt_mul_of_pos_left hb hv
  linarith only [hd,hs,hlt]

theorem gap {b : ℕ} (hb : 256*b < P.c) (he : 2 ∣ n) (ht : 4*P.t*P.A ≤ n)
    (H : SimpleGraph (P.config hn).Node) (hH : H ≤ (P.config hn).product)
    (hs : (edges H).card ≤ b*Fintype.card (P.config hn).Node) :
    ∃ p ∈ (P.config hn).demands, (P.config hn).product.Reachable p.1 p.2 ∧
      (P.config hn).product.edist p.1 p.2 + P.t ≤ H.edist p.1 p.2 :=
  (P.config hn).lower (P.copies hn ht) (fun a => ⟨(P.separation hn a).prices⟩)
    H hH (P.budget hn hb he H hs)

end
end Unlayered.Pairwise.Param
