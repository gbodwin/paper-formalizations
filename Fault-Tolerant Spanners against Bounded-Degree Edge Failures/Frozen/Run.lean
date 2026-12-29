prelude
import Stage

namespace Corrected
open JointCover Host SparseHost Uniform ExactOrder
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {phys : E → V × V} {input H : List E} {vs : List V} {s f L ell u n p : Nat}

def base (n u : Nat) := root (n.log2+1) u * 168

def fits (n L u : Nat) := overhead (n.log2+1) L ^ (2048*u) ≤ n

def skip (n f s L : Nat) := n < f ∨ s ≤ 22 ∨ ¬ fits n L 1

def chosen (n f s L u : Nat) := f ≤ n ∧ 22 < s ∧ 0 < u ∧
  22*u ≤ s ∧ fits n L u ∧ (u = s/22 ∨ ¬ fits n L (u+1))

/-- Mathematical algorithm. The output choices do not depend on the
fault set, the value of ell or any rigidity guarantee. -/
def Run (phys : E → V × V) (input : List E) (vs : List V) (f s L : Nat) (H : List E) :=
  (skip vs.length f s L ∧ H = input) ∨
  ∃ u, chosen vs.length f s L u ∧
    ∃ w : Stage phys input vs f (base vs.length u) u, H = w.output

theorem base_spec (hu : 0 < u) (n : Nat) :
    1 < base n u ∧ n ≤ base n u ^ (20*u) := by
  obtain ⟨hr,_,hrn,_⟩ := root_bounds hu (Nat.succ_pos n.log2)
  have h : root (n.log2+1) u ≤ base n u := Nat.le_mul_of_pos_right _ (by decide)
  exact ⟨Nat.le_trans hr h,Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.le_trans hrn (Nat.pow_le_pow_left h _))⟩

theorem cap_pos (h : fits n L u) : 0 < n :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by unfold overhead; omega)) h

theorem run_exists (phys : E → V × V) (input : List E) (f s L : Nat)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) :
    ∃ H, Run phys input vs f s L H := by
  by_cases h : skip vs.length f s L
  · exact ⟨input,.inl ⟨h,rfl⟩⟩
  have hf : f ≤ vs.length := Nat.le_of_not_gt (fun h' => h (.inl h'))
  have ht : 22 < s := Nat.lt_of_not_le (fun h' => h (.inr (.inl h')))
  have hc : fits vs.length L 1 := Classical.byContradiction (fun h' => h (.inr (.inr h')))
  have hp := cap_pos hc
  obtain ⟨u,hu,cap,stop⟩ := choose_depth hp (overhead (vs.length.log2+1) L) (s/22)
  have hne : 0 ≠ s/22 := by clear stop cap; omega
  have hu' : 0 < u := by
    cases u with
    | zero =>
      have hlt := stop.resolve_left hne
      rw [Nat.zero_add] at hlt
      unfold fits at hc
      exact False.elim (Nat.not_le_of_lt hlt hc)
    | succ => omega
  obtain ⟨hm,hs⟩ := base_spec hu' vs.length
  obtain ⟨w⟩ := realize phys input f hv hn hm hu' hs
  exact ⟨w.output,.inr ⟨u,⟨hf,ht,hu',by omega,cap,stop.imp id Nat.not_le_of_lt⟩,w,rfl⟩⟩

noncomputable def FDSpanner (phys : E → V × V) (input : List E) (f s L : Nat)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) :=
  Classical.choose (run_exists phys input f s L hv hn)

theorem produces (phys : E → V × V) (input : List E) (f s L : Nat)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup) :
    Run phys input vs f s L (FDSpanner phys input f s L hv hn) :=
  Classical.choose_spec (run_exists phys input f s L hv hn)

theorem Run.distinct (h : Run phys input vs f s L H) (nd : input.Nodup) :
    H.Nodup := by
  rcases h with ⟨_,rfl⟩|⟨_,_,w,rfl⟩
  · exact nd
  · exact nd.filter _

theorem Run.keeps_bridge (h : Run phys input vs f s L H) (hf : 0 < f)
    {side : V → Bool} {e : E} (mem : e ∈ input) (cross : crosses side (phys e))
    (sole : ∀ a ∈ input, crosses side (phys a) → a = e) : e ∈ H := by
  rcases h with ⟨_,rfl⟩|⟨_,ch,w,rfl⟩
  · exact mem
  · exact (w.bridge_kept (base_spec ch.2.2.1 _).1 ch.2.2.1 hf mem cross sole).2.2

theorem full_cost (hs : 0 < s) (hf : 0 < f) (h : skip n f s L) :
    ∃ b, b^s ≤ 1024^s*n^22 ∧ n*n ≤ size n f (n.log2+1) b L := by
  by_cases hz : n = 0
  · exact ⟨0,by simp [hz,Nat.ne_of_gt hs],by simp [hz]⟩
  have hn : 0 < n := by omega
  by_cases ht : s ≤ 22
  · exact ⟨n,Nat.le_trans (Nat.pow_le_pow_right hn ht)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))),fits_full
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (loss_pos _ _)) (Nat.le_mul_of_pos_left _ hf))⟩
  refine ⟨1,by rw [Nat.one_pow]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hn),
    fits_full ?_⟩
  rw [Nat.one_mul]
  rcases h with h|h|h
  · exact Nat.le_trans (Nat.le_of_lt h) (Nat.le_mul_of_pos_right _ (loss_pos _ _))
  · contradiction
  · apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ hf)
    apply Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_le h))
    unfold loss
    generalize ha : 2048*1 = x
    generalize hb : (2050 : Nat) = y
    exact Nat.pow_le_pow_right (by unfold overhead; omega) (by omega)

theorem chosen.cost (ch : chosen n f s L u) (hf : 0 < f) :
    ∃ b, b^s ≤ 1024^s*n^22 ∧ sparsity n f (base n u) u ≤ size n f (n.log2+1) b L := by
  let p := n.log2+1
  let r := root p u
  let m := r*168
  obtain ⟨hfn,ht,hu,hsu,hcap,hstop⟩ := ch
  have hp : p = n.log2+1 := rfl
  have hup := cap_digits hp hcap
  have hn := cap_pos hcap
  obtain ⟨hr,hr',_,_⟩ := root_bounds hu (show 1 ≤ p by omega)
  have hn' : n ≤ 2^p := Nat.le_of_lt Nat.lt_log2_self
  have hm : 1 < m := (base_spec hu n).1
  have hmp : m ≤ (2^(p+100))^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans hr' (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.le_trans (by decide : 168 ≤ 2^100) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hc := (c_bound (by omega : 1 ≤ p+100) hu (by omega)
    (Nat.le_trans hn' (Nat.pow_le_pow_right (by decide) (by omega))) hfn hmp (Aligned.padding p)).1
  have hb := size_estimate (J := 1) (a := 0) (r := r) hm hf hu (by omega) rfl hc
  obtain ⟨b,hb',hprice⟩ := price hn hp (by omega : 22 ≤ s) hu hcap
    (hstop.imp id Nat.lt_of_not_le)
  exact ⟨b,hb',Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hprice)))⟩

theorem Run.cost (run : Run phys input vs f s L H)
    (hv : ∀ v, v ∈ vs) (nd : input.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e') (hs : 0 < s) (hf : 0 < f) :
    ∃ b, b^s ≤ 1024^s*vs.length^22 ∧ H.length ≤ size vs.length f (vs.length.log2+1) b L := by
  rcases run with ⟨h,rfl⟩|⟨u,ch,w,rfl⟩
  · obtain ⟨b,hb,hc⟩ := full_cost hs hf h
    exact ⟨b,hb,Nat.le_trans (simple_size hv inj _ nd) hc⟩
  · obtain ⟨b,hb,hc⟩ := ch.cost hf
    exact ⟨b,hb,Nat.le_trans (w.length_bound hv nd) hc⟩

theorem fits_mono {j : Nat} (h : j ≤ u) (hc : fits n L u) : fits n L j := by
  unfold fits at *
  exact Nat.le_trans (Nat.pow_le_pow_right (by unfold overhead; omega) (Nat.mul_le_mul_left 2048 h)) hc

theorem Run.stretch (run : Run phys input vs f s L H)
    (hv : ∀ v, v ∈ vs) (inj : ∀ e e', phys e = phys e' → e = e')
    (hf : 0 < f) (he : 0 < ell)
    (hi : ¬ skip vs.length f s L → Hypothesis vs.length s L ell) :
    FaultSpanner phys input H f ell := by
  rcases run with ⟨_,rfl⟩|⟨u,ch,w,rfl⟩
  · refine ⟨fun _ h => h,?_⟩
    intro F _ _ x y t hp
    exact enlarge (fun _ h => h) (Nat.le_mul_of_pos_right _ he) hp
  obtain ⟨hfn,ht,hu,hsu,hcap,_⟩ := ch
  obtain ⟨hm,hs⟩ := base_spec hu vs.length
  have hsp := w.survives hv inj hm hu hs hf
  have hc : fits vs.length L 1 := fits_mono hu hcap
  have hr := hi (by rintro (h|h|h); exact Nat.not_lt_of_ge hfn h; exact Nat.not_le_of_lt ht h; exact h hc)
  have hb := pointwise_stretch (cap_pos hcap) hu (cap_digits rfl hcap) hsu hcap hr
  refine ⟨hsp.1,?_⟩
  intro F hn hd x y t hp
  exact enlarge (fun _ h => h) (Nat.mul_le_mul_left t hb) (hsp.2 F hn hd x y t hp)
end Corrected
