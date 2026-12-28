import RestorableShortestPaths.DelayTail
import RestorableShortestPaths.Sampler

/-! # Bounded fair-bit sampling for private prime-field seeds

Each coefficient uses a single fixed-width binary word, reduced modulo the
prime. Residues need not be exactly uniform. A sufficiently large raw word
increases the probability of any *joint* bad event by at most four. All
multiplicity and probability comparisons are finite counting bounds.
-/

namespace RestorableShortestPaths.Schedule.Coins

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p T : Nat}

def reduce [NeZero p] (a : ι → Fin T) : ι → Fin p :=
  fun i => ⟨(a i).val%p,Nat.mod_lt _ (NeZero.pos _)⟩

theorem multiplicity [NeZero p] (B : Finset (ι → Fin p)) :
    (Finset.univ.filter (fun a : ι → Fin T => reduce a ∈ B)).card ≤
      B.card * (T/p+1)^(Fintype.card ι) := by
  classical
  let quo (x : Fin T) : Fin (T/p+1) := ⟨x.val/p,Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)⟩
  let enc (a : ι → Fin T) := (reduce (p := p) a,fun i => quo (a i))
  have hi : Function.Injective enc := by
    intro a b he
    funext i
    have hr := congrArg Fin.val (congrFun (congrArg Prod.fst he) i)
    have hq := congrArg Fin.val (congrFun (congrArg Prod.snd he) i)
    change (a i).val%p = (b i).val%p at hr
    change (a i).val/p = (b i).val/p at hq
    exact Fin.ext (by rw [← Nat.mod_add_div (a i).val p,hr,hq,Nat.mod_add_div])
  have hm := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun a : ι → Fin T => reduce a ∈ B))
    (t := B ×ˢ (Finset.univ : Finset (ι → Fin (T/p+1)))) enc
    (fun a ha => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).2,Finset.mem_univ _⟩) hi.injOn
  simpa [Finset.card_product,Fintype.card_fun] using hm

private theorem expansion (p T b : Nat) (hT : 0 < T) (hb : p*b ≤ T) :
    (T+p)^b ≤ 4*T^b := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have he : Real.exp 1 ≤ 4 := by
    have hh := Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)
    norm_num at hh ⊢
    linarith
  have hf : ((T : ℝ)+p) = (1+(p : ℝ)/T)*T := by field_simp
  have hl : (b : ℝ)*((p : ℝ)/T) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ ht,one_mul]
    exact_mod_cast (Nat.mul_comm p b ▸ hb)
  have hh : ((T : ℝ)+p)^b ≤ 4*(T : ℝ)^b := by
    rw [hf,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (Real.exp ((p : ℝ)/T))^b := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp ((p : ℝ)/T)]) _
      _ = Real.exp ((b : ℝ)*((p : ℝ)/T)) := (Real.exp_nat_mul _ _).symm
      _ ≤ 4 := (Real.exp_le_exp.mpr hl).trans he
  exact_mod_cast hh

theorem transfer [NeZero p] (B : Finset (ι → Fin p)) (scale : Nat)
    (hB : B.card*scale ≤ p^(Fintype.card ι)) (hT : 0 < T) (hh : p*Fintype.card ι ≤ T) :
    (Finset.univ.filter (fun a : ι → Fin T => reduce a ∈ B)).card * scale ≤
      4*T^(Fintype.card ι) := by
  let b := Fintype.card ι
  have hv : p*(T/p+1) ≤ T+p := by rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  calc
    _ ≤ B.card*(T/p+1)^b*scale := Nat.mul_le_mul_right _ (multiplicity B)
    _ = (B.card*scale)*(T/p+1)^b := by ring
    _ ≤ p^b*(T/p+1)^b := Nat.mul_le_mul_right _ hB
    _ = (p*(T/p+1))^b := (Nat.mul_pow ..).symm
    _ ≤ (T+p)^b := Nat.pow_le_pow_left hv _
    _ ≤ _ := expansion p T b hT hh

end RestorableShortestPaths.Schedule.Coins
