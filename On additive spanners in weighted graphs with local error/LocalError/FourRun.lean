import LocalError.FourBinary
namespace LocalError.DP
open SimpleGraph Finset Network Ordered Bernoulli Bits
variable {n : ℕ}

def fifth (n : ℕ) := (chooseMin id ((List.range (n+1)).filter fun i => decide (n ≤ i^5))).getD 0

theorem fifth_spec (hn : 0 < n) :
    0 < fifth n ∧ (fifth n)^2 ≤ 3*n ∧ n ≤ (fifth n)^5 ∧ (fifth n)^5 ≤ 2^5*n := by
  let L := (List.range (n+1)).filter fun i => decide (n ≤ i^5)
  have mem (i) : i ∈ L ↔ i ≤ n ∧ n ≤ i^5 := by simp [L]
  have hm : n ∈ L := (mem n).mpr ⟨le_rfl,by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 5)⟩
  unfold fifth
  cases h : chooseMin id L with
  | none => rw [(empty_iff ..).mp h] at hm; contradiction
  | some r =>
    obtain ⟨hl,l,a,he,_⟩ := first_min _ _ h
    obtain ⟨h1,h2⟩ := (mem r).mp (by rw [he];simp)
    have hr : 0 < r := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0] at h2
      simp at h2
      omega
    have low (i) (hi : n ≤ i^5) : r ≤ i := by
      by_cases hu : i ≤ n
      · exact hl i ((mem i).mpr ⟨hu,hi⟩)
      omega
    obtain ⟨s,_,hs,hs'⟩ := rounding n 5 (by decide) hn
    change 0 < r ∧ r^2 ≤ 3*n ∧ n ≤ r^5 ∧ r^5 ≤ 2^5*n
    refine ⟨hr,?_,h2,(Nat.pow_le_pow_left (low s hs) _).trans hs'⟩
    by_cases hh : r ≤ 2
    · nlinarith
    have hp : (r-1)^5 < n := by
      by_contra! ht
      have := low _ ht
      omega
    calc
      _ ≤ (2*(r-1))^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*(r-1)^2 := by ring
      _ ≤ (r-1)^3 * (r-1)^2 := Nat.mul_le_mul_right _ (le_trans
        (by decide : 4 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _))
      _ = (r-1)^5 := by ring
      _ ≤ _ := by omega

abbrev Input (n j q : ℕ) := Supply (stackSize n ((fifth n)^2) j) q

def run (L : Table n) (j q : ℕ) (f : Input n j q) : Option (Outcome n) :=
  if clean L then some (binary (graph L) (weight L) (fifth n) j q f) else none

theorem run_spec (L : Table n) (hc : clean L = true) (hn : 0 < n)
    (P : Finset (Fin n × Fin n)) (j q : ℕ) :
    ∃ D : Finset (Input n j q),
      (2^q*128^j)*D.card ≤ (128^j+2^q*P.card)*Fintype.card (Input n j q) ∧
      ∀ f : Input n j q, ∃ o, DP.run L j q f = some o ∧ bounded (fifth n) j q o ∧
        (model L hc).Valid o.result.edges ∧
        o.result.edges.card ≤ j*(244800*(n*(fifth n)^2)) ∧
        o.result.edges.card^5 ≤ (979200*j)^5*n^7 ∧
        (f ∉ D → (model L hc).Spans P o.result.edges 4) := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  obtain ⟨hr,hl,he,hu⟩ := fifth_spec hn
  obtain ⟨D,hd,h⟩ := binary_guarantee (N := model L hc) (w := weight L)
    (fun _ => rfl) P _ j q hr hl he
  refine ⟨D,hd,?_⟩
  intro f
  obtain ⟨hb,hv,hs,hg⟩ := h f
  rw [DP.run,ite_eq_left hc]
  refine ⟨_,rfl,hb,hv,hs,(Nat.pow_le_pow_left hs 5).trans ?_,hg⟩
  calc
    _ = (244800*j*n)^5*((fifth n)^5)^2 := by ring
    _ ≤ (244800*j*n)^5*(2^5*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = _ := by ring

end LocalError.DP
