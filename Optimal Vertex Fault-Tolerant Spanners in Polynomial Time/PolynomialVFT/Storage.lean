import PolynomialVFT.DistinctFamily

namespace PolynomialVFT.Separate

def width (q B L : ℕ) := 55 + 7*(Nat.log 2 B+1) + 4*(Nat.log 2 q+1) + 2*L

def Kernel.fields : Kernel → List ℕ
  | .low => [0]
  | .poly p r a b c e => [1,p,r,a,b,c,e]

def Code.fields : Code → List ℕ
  | .plain k => 0 :: k.fields
  | .marked k b m w => [1,b,m] ++ k.fields ++ w.toList
  | .rotated k b t m w => [2,b,t,m] ++ k.fields ++ w.toList

variable {q B L : ℕ}

theorem limit_lt (q B L : ℕ) : limit q B L < 2^width q B L := by
  have hb := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
  have hq := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hl := (Nat.lt_two_pow_self (n := L)).le
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2^54)
    (Nat.pow_le_pow_left hb 7)) (Nat.pow_le_pow_left hq 4)) (Nat.pow_le_pow_left hl 2))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold width
  omega

theorem parameter_cap :
    16*q*(4*B)*(3*L) ≤ limit q B L := by
  rw [show 16*q*(4*B)*(3*L) = 192*B*q*L by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 192 ≤ 2^54)
    (Nat.le_self_pow (by decide : 7 ≠ 0) _)) (Nat.le_self_pow (by decide : 4 ≠ 0) _))
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem kernel_width {k : Kernel} (hq : 0 < q) (hb : 1 ≤ B) (hl : 1 ≤ L)
    (h : k.small L (stages L) q B) :
    k.fields.length ≤ 7 ∧ ∀ a ∈ k.fields, a < 2^width q B L := by
  have hh := (parameter_cap (q := q) (B := B) (L := L)).trans_lt (limit_lt q B L)
  have ht : 1 < 2^width q B L := by
    have : 0 < 16*q*(4*B)*(3*L) := by positivity
    omega
  cases k with
  | low => simp [Kernel.fields]
  | poly p r a b c e =>
    obtain ⟨hp,hr,ha,hb',hc,he⟩ := h
    have hd : stages L ≤ 3*L := by unfold stages; have := Nat.log_le_self 2 L; omega
    have hp' : p < 2^width q B L := hp.trans_lt ((show
      8*q*(4*B)*L ≤ 16*q*(4*B)*(3*L) by nlinarith only [Nat.zero_le (q*B*L)]).trans_lt hh)
    have hr' := hr.trans_lt ((Nat.mul_le_mul_left (16*q*(4*B)) hd).trans_lt hh)
    simp only [Kernel.fields,List.length_cons,List.length_nil,List.mem_cons,List.not_mem_nil]
    grind

theorem storage {c : Code} (hq : 0 < q) (hb : 1 ≤ B) (hl : 1 ≤ L)
    (h : c.small L (stages L) q B (limit q B L)) :
    c.fields.length ≤ width q B L + 11 ∧ ∀ a ∈ c.fields, a < 2^width q B L := by
  let W := width q B L
  have h1 : 55 ≤ W := by unfold W width; omega
  have h2 : W < 2^W := Nat.lt_two_pow_self
  have h3 : q < 2^W := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold W width; omega))
  have h4 : Nat.log 2 (limit q B L) < W :=
    Nat.log_lt_of_lt_pow (by unfold limit; positivity) (limit_lt q B L)
  have hv {m k : ℕ} (w : Vector ℕ m) (hk : k ≤ q) (hm : ∀ i : Fin m, w[i.val] < k) :
      ∀ a ∈ w.toList, a < 2^W := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    rw [Vector.getElem_toList]
    exact (hm ⟨i,by simpa using hi⟩).trans (hk.trans_lt h3)
  cases c with
  | plain k =>
    obtain ⟨hn,hv'⟩ := kernel_width hq hb hl h
    simp only [Code.fields,List.length_cons,List.mem_cons]
    exact ⟨by omega,fun a ha => ha.elim (by rintro rfl; positivity) (hv' a)⟩
  | marked k b m w =>
    obtain ⟨hk,hb',hm,hw⟩ := h
    obtain ⟨hn,hv'⟩ := kernel_width hq hb hl hk
    have ht := hv w le_rfl hw
    simp only [Code.fields,List.length_append,List.length_cons,List.length_nil,
      Vector.length_toList,List.mem_append,List.mem_cons,List.not_mem_nil]
    change _ ≤ W+11 ∧ ∀ a, _ → a < 2^W
    refine ⟨by omega,fun a ha => ?_⟩
    rcases ha with ((rfl|rfl|rfl|hf)|ha)|ha
    · omega
    · omega
    · omega
    · contradiction
    · exact hv' a ha
    · exact ht a ha
  | rotated k b t m w =>
    obtain ⟨hk,hb',_,ht,hm,hw⟩ := h
    obtain ⟨hn,hv'⟩ := kernel_width hq hb hl hk
    have hs := hv w ht hw
    simp only [Code.fields,List.length_append,List.length_cons,List.length_nil,
      Vector.length_toList,List.mem_append,List.mem_cons,List.not_mem_nil]
    change _ ≤ W+11 ∧ ∀ a, _ → a < 2^W
    refine ⟨by omega,fun a ha => ?_⟩
    rcases ha with ((rfl|rfl|rfl|rfl|hf)|ha)|ha
    · omega
    · omega
    · omega
    · omega
    · contradiction
    · exact hv' a ha
    · exact hs a ha
end PolynomialVFT.Separate
