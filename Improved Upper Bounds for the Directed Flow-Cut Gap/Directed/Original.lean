import Directed.Expected
import Directed.Compute
import Directed.Nine
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {G : V → V → Prop} [DecidableRel G] {L ρ : ℝ} {p : Law (Finset V)}

def P0 (G : V → V → Prop) [DecidableRel G] (L : ℝ) : Finset (Pair V) :=
  univ.filter fun j => 1 ≤ Program.metric G (fun _ => 1/L) j.1 j.2
def w0 (L : ℝ) : Weights V := fun _ _ => 1/L
def Original (G : V → V → Prop) [DecidableRel G] (L ρ : ℝ) (p : Law (Finset V)) :=
  Run G ρ (P0 G L) univ (w0 L) (1/L) p

theorem start (hl : 0 < L) : OK G (P0 G L) univ (w0 L) (1/L) := by
  refine ⟨fun _ _ => by unfold w0; positivity,fun _ _ _ => le_rfl,?_⟩
  intro j
  exact (Program.metric_far (fun _ => (by positivity : 0 ≤ 1/L))).mp (mem_filter.mp j.property).2

theorem original_exists (G : V → V → Prop) [DecidableRel G] (hl : 0 < L) (ρ : ℝ) :
    ∃ p, Original G L ρ p := run_exists ρ (start hl) (by positivity)

theorem correct (hl : 0 < L) (run : Original G L ρ p) (i : p.I) :
    Program.Transversal G L (univ \ p.out i) := by
  intro a b hab l hlst
  have he : (a,b) ∈ P0 G L := by
    refine mem_filter.mpr ⟨mem_univ _,(Program.metric_far (fun _ => (by positivity : 0 ≤ 1/L))).mpr
      ((far_simple (fun _ => by positivity)).mpr ?_)⟩
    intro t h
    simp only [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup h.2.1,mul_one_div]
    exact (one_le_div hl).mpr (hab _ h)
  by_contra! e
  apply (run_correct run (start hl) (by positivity) i).2 _ he
  exact hlst.1.can fun x hx => by simpa using e x hx

theorem initial_mass (hl : 1 ≤ L) :
    W (P0 G L) univ (w0 L) ≤ (Fintype.card V:ℝ)^3 := by
  have e : (1:ℝ)/L ≤ 1 := div_le_self zero_le_one hl
  have hs : ((P0 G L).card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by
    have he := card_le_univ (P0 G L)
    simpa [Pair,sq] using (Nat.cast_le (α:=ℝ)).mpr he
  simp only [W,w0,sum_const,card_univ,nsmul_eq_mul]
  calc
    _ ≤ (Fintype.card V:ℝ)^2 * (Fintype.card V*1) := by gcongr
    _ = _ := by ring

theorem bill_eq (U : Finset V) : bill U = ((univ \ U).card:ℝ) := by
  rw [card_sdiff_of_subset (subset_univ U),card_univ,Nat.cast_sub (card_le_univ _)]
  rfl

end Directed.Adaptive
