prelude
import SamplingAudit
namespace Lottery
open JointCover Host SparseHost Uniform Corrected Rounding ExactOrder
variable {V E I : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {input : List E} {vs : List V} {f k u n : Nat}
  {seeds : List I} {d : I} {law : List (List E)}

theorem stretch (ch : chosen n f (22*k) 1 u) : (outL u)^(40*u+2) ≤ k^(714*k) := by
  have hk : 2 ≤ k := by have := ch.2.1; omega
  have hu : u ≤ k := by have := ch.2.2.2.1; omega
  have h : outL u ≤ k^17 := by
    rw [(Uniform.shape u).2,show 17 = 14+3 by decide,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_trans (by decide : 16000 ≤ 2^14) (Nat.pow_le_pow_left hk _))
      (Nat.pow_le_pow_left hu _)
  apply Nat.le_trans (Nat.pow_le_pow_left h _)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem unpeeled (p : procedure phys input vs f (22*k) 1 d seeds law)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup) (inj : ∀ e e', phys e = phys e' → e = e')
    (hk : 0 < k) (hf : 0 < f) :
    safe law (targetBound phys input vs.length f (22*k) (k^(714*k)) (coefficient 1) 0 0)
      (vs.length^6) := by
  have hs : 0 < 22*k := by omega
  have hL : 1 ≤ 1*(vs.length.log2+1+1)^0 := by simp
  have hprice (b : Nat) := uniform_loss (n := vs.length) (b := b) (p := vs.length.log2+1)
    (J := 1) (a := 0) (f := f) hL
  have e : vs.length.log2+1+100 = vs.length.log2+101 := by omega
  simp only [e] at hprice
  rcases p with ⟨h,rfl⟩|⟨u,ch,w,paths,opt,rfl⟩
  · have hb : targetBound phys input vs.length f (22*k) (k^(714*k)) (coefficient 1) 0 0 input := by
      obtain ⟨b,hb,hc⟩ := full_cost hs hf h
      refine ⟨nd,⟨fun _ h => h,?_⟩,b,hb,Nat.le_trans (simple_size hv inj input nd)
        (Nat.le_trans hc (hprice b))⟩
      intro F _ _ x y t hp
      exact enlarge (fun _ h => h) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)) hp
    simp [safe,Sample.count,hb]
  · have hl := stage w d opt hv nd inj ch.2.2.1 hf (cap_pos ch.2.2.2.2.1)
    have pre : safe (draw d seeds (jobs w)) (fun t => result phys input (output w paths t) f
        ((outL u)^(40*u+2)) (sparsity vs.length f (base vs.length u) u)) (vs.length^6) :=
      ⟨by rw [length_draw]; exact Nat.pow_pos opt.1.positive,hl⟩
    apply pre.map
    intro t h
    obtain ⟨b,hb,hc⟩ := ch.cost hf
    refine ⟨h.1,⟨h.2.1.1,?_⟩,b,hb,Nat.le_trans h.2.2 (Nat.le_trans hc (hprice b))⟩
    intro F hn hd x y r pr
    exact enlarge (fun _ h => h) (Nat.mul_le_mul_left r (stretch ch)) (h.2.1.2 F hn hd x y r pr)

def guarantee (phys : E → V × V) (input : List E) (n f k : Nat) (H : List E) :=
  H.Nodup ∧ FaultSpanner phys input H f (k^(714*k)) ∧
    ∃ y, y^k ≤ 1024^k*n ∧ H.length ≤ (coefficient 1+1)*f*n*y*(n.log2+101)^2060

theorem theorem_1_13 (p : peeled phys input vs f (22*k) 1 d seeds law)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup) (inj : ∀ e e', phys e = phys e' → e = e')
    (hk : 0 < k) (hf : 0 < f) :
    safe law (guarantee phys input vs.length f k) (vs.length^6) := by
  have peel := MinDegree.lemma_4_4 phys input hv (f*Corrected.factor vs.length (22*k))
  obtain ⟨ls,h,rfl⟩ := p
  apply (unpeeled h hv (peel.edges.nodup nd) inj hk hf).map
  rintro H ⟨_,sp,b,hb,hcost⟩
  obtain ⟨hd,hsp,hc⟩ := join_output peel.split nd sp (Nat.pow_pos hk)
  obtain ⟨y,hy,hz⟩ := combine_cost (J := 1) (a := 0) (k := 0) (by omega : 0 < 22*k) hb peel.bill hcost
  rw [show (0+1)*2050+10 = (2060 : Nat) by decide] at hz
  refine ⟨hd,hsp,y,?_,Nat.le_trans hc hz⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 22 ≠ 0)).mp
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k]
  exact hy
end Lottery
