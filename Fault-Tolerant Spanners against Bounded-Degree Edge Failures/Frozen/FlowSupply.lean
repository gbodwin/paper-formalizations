prelude
import Calibration
namespace Rounding
open JointCover
variable {V E A I : Type} [DecidableEq E] {virt : A → V × V} {phys : E → V × V}
  {D : List A} {G : List E} {S : List I} {paths : A → I → List E} {L C : Nat}

theorem Options.fractional (h : Options virt phys D G L C S paths) :
    Fractional virt phys D G L C S paths := by
  refine ⟨h.positive,h.legal,h.simple,fun e he => ?_⟩
  rw [Nat.mul_assoc 100]
  exact Nat.mul_le_mul (by decide) (h.mean e he)

theorem fractional_supply (hs : 0 < S.length) :
    (∃ p, Embeds virt phys D G L C p) ↔
    (∃ paths, Options virt phys D G L C S paths ∧
      ∀ i ∈ S, Embeds virt phys D G L C (fun a => paths a i)) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨paths,opt,sub⟩ := menu (plans := fun _ => p) hs (fun _ _ => hp)
    refine ⟨paths,opt,fun i hi => ⟨fun a ha => opt.legal a ha i hi,?_⟩⟩
    intro e
    have h := hp.2 e
    rw [mjoin] at h
    rw [mjoin]
    apply Nat.le_trans _ h
    apply mono
    intro a ha
    by_cases he : e ∈ paths a i
    · have hl := summand (sub a ha i hi he) (hit e)
      exact Nat.le_trans (Fabric.oneHit (opt.simple a ha i hi) e) (by simpa [hit] using hl)
    · simp only [Host.no_hit he]; exact Nat.zero_le _
  · rintro ⟨paths,_,h⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos hs
    exact ⟨_,h i hi⟩
end Rounding

namespace Lottery
open JointCover Fabric Host SparseHost Bounds Pad Paper Grid Uniform Corrected Rounding
variable {V E I : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {input : List E} {vs : List V} {f u : Nat} {seeds : List I}
  (w : Stage phys input vs f (base vs.length u) u)

def relaxed (seeds : List I) (paths : Tag w.z → I → List E) :=
  Fractional (Pad.physical w.B) phys (jobs w) w.residual (hops u)
    (congestion vs.length f (base vs.length u) u) seeds paths ∧
  ∀ a ∈ jobs w, ∀ i ∈ seeds, (Pad.physical w.B a).1 = (Pad.physical w.B a).2 → paths a i = []

theorem supply (phys : E → V × V) (input : List E) (f : Nat)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (hu : 0 < u) (hs : 0 < seeds.length) :
    ∃ w : Stage phys input vs f (base vs.length u) u, ∃ paths,
      feasible w seeds paths ∧ relaxed w seeds paths := by
  obtain ⟨hm,hs'⟩ := base_spec hu vs.length
  obtain ⟨w⟩ := realize phys input f hv hn hm hu hs'
  obtain ⟨paths,h⟩ := available w hs
  exact ⟨w,paths,h,h.1.fractional,h.2⟩

theorem stage_with_loss (d : I) {paths : Tag w.z → I → List E} (opt : relaxed w seeds paths)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup) (inj : ∀ e e', phys e = phys e' → e = e')
    (hu : 0 < u) (hf : 0 < f) (hn : 0 < vs.length) :
    safe (draw d seeds (jobs w)) (fun t =>
      result phys input (output w paths t) f ((outL u)^(40*u+2))
        (sparsity vs.length f (base vs.length u) u)) (vs.length^6) := by
  let m := base vs.length u
  let C := congestion vs.length f m u
  obtain ⟨hr,_,hs,_⟩ := root_bounds hu (Nat.succ_pos vs.length.log2)
  have hsize := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := vs.length))) hs
  have cov := padded_cover w.B w.geo
  obtain ⟨hc,hl⟩ := positive (n := vs.length) (f := f) (m := m) hu
  have cp : 0 < C := Nat.pos_of_mul_pos_right hc
  have sub : w.residual ⊆ input := fun _ he => (w.split _).mpr (List.mem_append_right _ he)
  have ht := lemma_3_3 (d := d) sub cov.unique cp (exponent hu _ _ _) opt.1
  refine ⟨by rw [length_draw]; exact Nat.pow_pos opt.1.positive,?_⟩
  apply Nat.le_of_mul_le_mul_right (c := vs.length*vs.length) _ (Nat.mul_pos hn hn)
  rw [Nat.mul_assoc,Nat.mul_comm (draw _ _ _).length]
  apply Nat.le_trans _ (Nat.le_trans ht (Nat.mul_le_mul_right _ (simple_size hv inj input nd)))
  apply Nat.mul_le_mul _ (amplification hu (base_spec hu vs.length).1 f)
  unfold Sample.count
  apply mono
  intro t _
  by_cases he : Embeds (Pad.physical w.B) phys (jobs w) w.residual (hops u) (11*C/10)
      (pick paths t)
  · have good := transfer hv nd inj w.split cov hr hsize (budget_load w) hf
      (Nat.mul_pos (Nat.le_trans (by decide : 0 < 11*1/10) (Nat.div_le_div_right (Nat.mul_le_mul_left 11 cp))) (Nat.pos_of_mul_pos_left hc)) hl he
    have ok : result phys input (output w paths t) f ((outL u)^(40*u+2))
        (sparsity vs.length f m u) :=
      ⟨good.1,good.2.1,Nat.le_trans good.2.2
        (Nat.add_le_add w.charge (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w.supply)))⟩
    rw [Sample.no (fun h => h ok)]; exact Nat.zero_le _
  · exact Nat.le_trans (show Sample.bit _ ≤ 1 from by unfold Sample.bit; split <;> decide) (Nat.le_of_eq (Sample.yes he).symm)
end Lottery
