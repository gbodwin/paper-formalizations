prelude
import Peel

namespace Corrected
open JointCover Host SparseHost ExactOrder
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {phys : E → V × V} {G H K input : List E} {vs : List V}
  {s f n a J k b x p L ell : Nat}
  {offset : Nat → Nat} {threshold limit : Nat → Nat → Nat}

/-- A dyadic rounding of the degree scale. -/
def factor (n s : Nat) := if n = 0 then 0 else 2^(n.log2/s)

theorem factor_range (hn : 0 < n) (hs : 0 < s) :
    1 ≤ factor n s ∧ factor n s ^ s ≤ n ∧ n < (2 * factor n s)^s := by
  simp only [factor,Nat.ne_of_gt hn,↓reduceIte]
  have hl := Nat.mul_div_le n.log2 s
  have hr : n.log2 < (n.log2/s+1)*s :=
    (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
  refine ⟨Nat.pow_pos (by decide),?_,?_⟩
  · rw [← Nat.pow_mul,Nat.mul_comm]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hl)
      (Nat.log2_self_le (Nat.ne_of_gt hn))
  · rw [Nat.mul_comm,← Nat.pow_succ,← Nat.pow_mul]
    exact (Nat.log2_lt (Nat.ne_of_gt hn)).mp hr

def unite (input K H : List E) := input.filter (fun e => decide (e ∈ K ++ H))

theorem join_output (split : Split input K G) (nd : input.Nodup)
    (sp : FaultSpanner phys G H f ell) (he : 0 < ell) :
    (unite input K H).Nodup ∧ FaultSpanner phys input (unite input K H) f ell ∧
      (unite input K H).length ≤ K.length + H.length := by
  have hp := Transfer.along_split split (append_kept K sp he)
  have hn : (unite input K H).Nodup := nd.filter _
  have sub : unite input K H ⊆ K ++ H :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨hn,⟨fun _ h => hp.1 _ (sub h),?_⟩,by simpa using hn.length_le_of_subset sub⟩
  intro F hF hd x y t ht
  apply enlarge _ (Nat.le_refl _) (hp.2 F hF hd x y t ht)
  intro e he
  obtain ⟨ha,hb⟩ := avoid_iff.mp he
  exact avoid_iff.mpr ⟨List.mem_filter.mpr ⟨hp.1 e ha,decide_eq_true ha⟩,hb⟩

noncomputable def peeledFDSpanner (phys : E → V × V) (input : List E) (f s L : Nat)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) :=
  let p := MinDegree.run phys (f*factor vs.length s) vs.length vs input
  unite input p.removed (FDSpanner phys p.remaining f s L hv hn)

theorem combine_cost (hs : 0 < s) (hb : b^s ≤ 1024^s*n^(22+2050*k))
    (hk : x ≤ n*(f*factor n s)) (hp : p ≤ coefficient J*f*n*b*(n.log2+101)^((a+1)*2050+10)) :
    ∃ y, y^s ≤ 1024^s*n^(22+2050*k) ∧
    x+p ≤ (coefficient J+1)*f*n*y*(n.log2+101)^((a+1)*2050+10) := by
  let y := max (factor n s) b
  have hr : factor n s ^ s ≤ 1024^s*n^(22+2050*k) := by
    by_cases hz : n = 0
    · simp [factor,hz,Nat.zero_pow hs]
    have hn : 0 < n := by omega
    have h1 := (factor_range hn hs).2.1
    have h2 : n ≤ n^(22+2050*k) := by
      simpa using Nat.pow_le_pow_right (n := n) hn (show 1 ≤ 22+2050*k by omega)
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have hy : y^s ≤ 1024^s*n^(22+2050*k) := by
    unfold y
    rcases Nat.le_total b (factor n s) with h|h
    · rwa [Nat.max_eq_left h]
    · rwa [Nat.max_eq_right h]
  refine ⟨y,hy,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.add_comm x]
  apply Nat.add_le_add
  · exact Nat.le_trans hp (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))
  · rw [← Nat.mul_assoc,Nat.mul_comm n f] at hk
    exact Nat.le_trans hk (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))

theorem peeled_guarantee (scheme : Schedule offset threshold limit J a k)
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (nd : input.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hs : 0 < s) (hf : 0 < f) :
    let H := peeledFDSpanner phys input f s (effective vs.length (offset s) (threshold vs.length s)) hv hn
    H.Nodup ∧ FaultSpanner phys input H f (limit vs.length s) ∧
    ∃ y, y^s ≤ 1024^s*vs.length^(22+2050*k) ∧
      H.length ≤ (coefficient J+1)*f*vs.length*y*(vs.length.log2+101)^((a+1)*2050+10) := by
  have peel := MinDegree.lemma_4_4 phys input hv (f*factor vs.length s)
  obtain ⟨_,sp,b,hb,hcost⟩ :=
    theorem_1_14 scheme phys _ hv hn (peel.edges.nodup nd) inj hs hf
  obtain ⟨hd,hsp,hc⟩ := join_output peel.split nd sp (scheme.positive _ _ hs)
  obtain ⟨y,hy,hz⟩ := combine_cost hs hb peel.bill hcost
  exact ⟨hd,hsp,y,hy,Nat.le_trans hc hz⟩
end Corrected
namespace Corrected
open JointCover
theorem peeled_bridge {V E : Type} [DecidableEq V] [DecidableEq E]
    {phys : E → V × V} {input : List E} {vs : List V} {f s L : Nat}
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) (hf : 0 < f)
    {side : V → Bool} {e : E} (mem : e ∈ input) (cross : crosses side (phys e))
    (sole : ∀ a ∈ input, crosses side (phys a) → a = e) :
    e ∈ peeledFDSpanner phys input f s L hv hn := by
  have p := MinDegree.lemma_4_4 phys input hv (f*factor vs.length s)
  apply List.mem_filter.mpr
  refine ⟨mem,decide_eq_true (List.mem_append.mpr ?_)⟩
  rcases List.mem_append.mp ((p.split e).mp mem) with h|h
  · exact .inl h
  · exact .inr ((produces _ _ _ _ _ hv hn).keeps_bridge hf h cross
      (fun a ha => sole a (p.edges.subset ha)))
end Corrected

namespace CallSite
open Moving

theorem family {i : Nat} (hi : 4 ≤ i) :
    let N := 2^(4*i)
    let W := 2^i
    let K := 4*i
    W^4 = N ∧ (W^2)^2 = N ∧ W^2 < N-1 ∧ K ≤ W ∧
    (N-1)*K ≤ 6*(N*W)*K ∧
    Expansion (graph (N-1)) (WeightedUnit (fun _ => W)) 6 (2^20) 1 K := by
  have ha : 4*i ≤ 2^i := by
    have aux (j : Nat) : 4*(4+j) ≤ 2^(4+j) := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [← Nat.add_assoc,Nat.pow_succ]; omega
    simpa [Nat.add_sub_of_le hi] using aux (i-4)
  let W := 2^i
  have hW : 16 ≤ W := by unfold W; omega
  have hb : W^4 = 2^(4*i) := by rw [Nat.mul_comm 4,Nat.pow_mul]
  have hc : (W^2)^2 = 2^(4*i) := by rw [← Nat.pow_mul]; exact hb
  have hd : W ≤ W^2 := by simpa using Nat.pow_le_pow_right (n := W) (by omega) (by decide : 1 ≤ 2)
  have he : W^2 < 2^(4*i)-1 := by
    rw [← hc,Nat.pow_two (W^2)]
    have := Nat.mul_le_mul_left (W^2) (show 2 ≤ W^2 by omega)
    omega
  refine ⟨hb,hc,he,ha,?_,clique_expansion (Nat.le_trans hd (Nat.le_of_lt he)) (by decide) (by omega)⟩
  have h := cut_cost (by omega : 0 < W) (by decide : 0 < 6) (4*i) (2^(4*i)-1)
  rwa [Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 2))] at h
end CallSite
