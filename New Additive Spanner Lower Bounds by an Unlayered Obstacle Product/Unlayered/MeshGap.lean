import Unlayered.MeshEstimates
namespace Unlayered.Pairwise.Mesh
open Grid Product SimpleGraph
open scoped Classical
noncomputable section
variable {P : Param} (M : Mesh P) {n : ℕ} (hn : 4*M.A ≤ n)

theorem match_vec (v : ↥M.directions) : v.val = M.vecO (M.matching.symm v) :=
  congrArg Subtype.val (M.matching.apply_symm_apply v).symm

def normal (v : ↥M.directions) : Functional M.directions v.val where
  A := Chain.D M.n
  B := Chain.S M.n (P.index (M.matching.symm v))
  support := by
    have he := M.exposes (M.matching.symm v)
    rw [← M.match_vec v] at he
    exact he

theorem quote (u v : ↥M.directions) : (M.normal u).score v.val =
    (M.outerF (M.matching.symm u)).score (M.vecO (M.matching.symm v)) := by
  simp only [Functional.score, Functional.form, normal, outerF]
  rw [M.match_vec u,M.match_vec v]

def separation (a : (M.config hn).Demand) : (M.config hn).Separation a P.t where
  outer := M.normal a.2
  inner := P.innerF ((M.config hn).label a)
  enough := by
    change (P.t : ℝ) ≤ P.B (M.matching.symm a.2)
    linarith only [(P.size_B (M.matching.symm a.2)).1,P.t_small,
      Nat.cast_nonneg (α := ℝ) P.L,Nat.cast_nonneg (α := ℝ) P.t]
  upper := by
    intro b
    change P.B (M.matching.symm a.2) * (M.normal a.2).score b.2.val + P.t ≤
      P.cost (M.matching.symm a.2) (M.matching.symm b.2) + ((P.m : ℝ)+1) ∨
      (len P.hi (M.matching.symm a.2) : ℝ) ≤ P.cost (M.matching.symm a.2) (M.matching.symm b.2)
    rw [M.quote a.2 b.2]
    exact M.compare_forward _ _
  lower := by
    intro b
    change P.cost (M.matching.symm a.2) (M.matching.symm b.2) + P.t ≤
      P.B (M.matching.symm a.2) * (M.normal a.2).score b.2.val + ((P.m : ℝ)+1)
    rw [M.quote a.2 b.2]
    exact M.compare_backward _ _

theorem even_A : 2 ∣ M.A := ⟨256*P.c*P.J*M.n,by unfold A; ring⟩
theorem volume : (M.config hn).outer.card*(M.config hn).m ≤ (M.config hn).iw*(M.config hn).ih := by
  change M.directions.card*P.m ≤ P.w*P.h
  rw [M.direction_count]
  exact P.slots

theorem node_bounds :
    n*n ≤ Fintype.card (M.config hn).Node ∧
      Fintype.card (M.config hn).Node ≤ 2*(n*n*(P.w*P.h)) := by
  obtain ⟨hl,hu⟩ := (M.config hn).size_bounds (M.volume hn)
  exact ⟨(Nat.le_mul_of_pos_right (n*n) (Nat.mul_pos P.wp P.hp)).trans hl,hu⟩

theorem copies (ht : 4*P.t*M.A ≤ n) (a : (M.config hn).Demand) :
    2*P.t ≤ len (M.config hn).ho a := by
  obtain ⟨_,_,_,_,_,_,ha,_⟩ := spec (M.config hn).ho a
  have he : n ≤ 2*len (M.config hn).ho a * M.A := by
    change (n : ℤ) ≤ 2*(len (M.config hn).ho a : ℤ) * M.A at ha
    exact_mod_cast ha
  have hh := Nat.le_of_mul_le_mul_right (ht.trans he) M.ap
  omega

theorem budget {b : ℕ} (hb : 256*b < P.c) (he : 2 ∣ n)
    (H : SimpleGraph (M.config hn).Node)
    (hs : (edges H).card ≤ b*Fintype.card (M.config hn).Node) :
    2*(edges H).card < (M.config hn).mass := by
  have hd := (M.config hn).density (M.volume hn) M.ap P.rp M.even_A he P.re P.he
  change Fintype.card (M.config hn).Node * (InnerGrid.W P.c).card ≤ _ at hd
  rw [InnerGrid.card] at hd
  have np : 0 < n := (Nat.mul_pos (by decide : 0 < 4) M.ap).trans_le hn
  have hv := (Nat.mul_pos np np).trans_le (M.node_bounds hn).1
  have hlt := Nat.mul_lt_mul_of_pos_left hb hv
  linarith only [hd,hs,hlt]

theorem gap {b : ℕ} (hb : 256*b < P.c) (he : 2 ∣ n) (ht : 4*P.t*M.A ≤ n)
    (H : SimpleGraph (M.config hn).Node) (hH : H ≤ (M.config hn).product)
    (hs : (edges H).card ≤ b*Fintype.card (M.config hn).Node) :
    ∃ p ∈ (M.config hn).demands, (M.config hn).product.Reachable p.1 p.2 ∧
      (M.config hn).product.edist p.1 p.2 + P.t ≤ H.edist p.1 p.2 :=
  (M.config hn).lower (M.copies hn ht) (fun a => ⟨(M.separation hn a).prices⟩)
    H hH (M.budget hn hb he H hs)

end
end Unlayered.Pairwise.Mesh
