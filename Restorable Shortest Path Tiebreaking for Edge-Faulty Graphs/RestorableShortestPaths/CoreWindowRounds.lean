import RestorableShortestPaths.CoreWindowBits

/-!
# Accounting for communication rounds

The pipeline itself costs j rounds per base source set. A preparation
stage exchanges the two incident delay words (one in each direction),
forwards one ancestor per slot and sends a full record frame. The serial
extra stage charges the lower-record search, ancestor relay, frame
exchange and final search separately. One setup slot and one final
edge-confirmation slot are charged for the entire construction.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n σ L T H B k c r D : Nat}

def prepare (σ H : Nat) := σ + H*σ + σ*(H+2)

def delayedRounds (σ L k : Nat) :=
  prepare σ (stored L (2*L)) + (L+2*L+delaySize σ L) * (3*k)

def serialRounds (σ T : Nat) :=
  let B := 4*T
  let H := stored T B
  let c₁ := capacity₁ σ H B
  let c₂ := capacity₂ σ T B
  prepare σ (stored H B) + (H+B+1)*c₁ + H*c₁ + c₁*(H+2) + (T+B+1)*c₂

def total₂ (n σ D c : Nat) :=
  let r := root n σ 2
  let j := pipeline n σ D 2
  1 + 2*j + delayedRounds σ (target n c r) (roundsLog n c) + 1

def total₃ (n σ D c : Nat) :=
  let r := root n σ 8
  let j := pipeline n σ D 8
  1 + 3*j + delayedRounds (middle n σ r) (target n c r) (roundsLog n c) +
    serialRounds σ (target n c (r^2)) + 1

theorem delayed_bound (hs : 0 < σ) (hl : 0 < L) (hk : 0 < k) :
    delayedRounds σ L k ≤ 72*σ*L*k := by
  have hp : prepare σ (stored L (2*L)) ≤ 15*σ*L := by
    unfold prepare stored width
    nlinarith
  have hq : delaySize σ L ≤ 16*σ*L := by
    apply (delay_range hs L).2.2.trans
    unfold capacity₁ width
    nlinarith
  have hd : L+2*L+delaySize σ L ≤ 19*σ*L := by nlinarith
  unfold delayedRounds
  apply (Nat.add_le_add (hp.trans (Nat.le_mul_of_pos_right _ hk))
    (Nat.mul_le_mul_right (3*k) hd)).trans
  exact le_of_eq (by ring)

theorem serial_bound (σ : Nat) (ht : 0 < T) :
    serialRounds σ T ≤ 3000*σ*T^3 := by
  let B := 4*T
  let H := stored T B
  have hp : prepare σ (stored H B) ≤ 33*σ*T := by
    unfold prepare H B stored width
    nlinarith
  have hl : H+B+1 + H + (H+2) ≤ 31*T := by unfold H B stored width;omega
  have hc : capacity₁ σ H B ≤ 26*σ*T := by
    unfold capacity₁ H B stored width
    nlinarith
  have hh : (H+B+1)*capacity₁ σ H B + H*capacity₁ σ H B +
      capacity₁ σ H B*(H+2) ≤ 806*σ*T^2 := by
    rw [Nat.mul_comm (capacity₁ σ H B) (H+2),← Nat.add_mul,← Nat.add_mul]
    exact (Nat.mul_le_mul hl hc).trans (le_of_eq (by ring))
  have hc' : capacity₂ σ T B ≤ 336*σ*T^2 := by
    have h₁ : width T B ≤ 6*T := by unfold width B;omega
    have h₂ : width T B+1 ≤ 7*T := by unfold width B;omega
    exact (Nat.mul_le_mul_left σ (Nat.mul_le_mul (Nat.mul_le_mul_left 8 h₂) h₁)).trans
      (le_of_eq (by ring))
  have hh' : (T+B+1)*capacity₂ σ T B ≤ 2016*σ*T^3 :=
    (Nat.mul_le_mul (show T+B+1 ≤ 6*T by unfold B;omega) hc').trans (le_of_eq (by ring))
  have ha : T ≤ T^3 := Nat.le_self_pow (by decide) _
  have hb : T^2 ≤ T^3 := Nat.pow_le_pow_right ht (by decide)
  have h₁ := hp.trans (Nat.mul_le_mul_left _ ha)
  have h₂ := hh.trans (Nat.mul_le_mul_left _ hb)
  change prepare σ (stored H B) + (H+B+1)*capacity₁ σ H B + H*capacity₁ σ H B +
    capacity₁ σ H B*(H+2) + (T+B+1)*capacity₂ σ T B ≤ _
  nlinarith only [h₁,h₂,hh',Nat.zero_le (σ*T^3)]

theorem delayed_scale (hs : 0 < σ) (hr : 0 < r) (n c : Nat) :
    delayedRounds σ (target n c r) (roundsLog n c) ≤ 144*(σ*r)*(roundsLog n c)^3 := by
  obtain ⟨hl,hu,_⟩ := window_bound n hr (roundsLog_pos n c)
  exact (delayed_bound hs hl (roundsLog_pos n c)).trans
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans (le_of_eq (by ring)))

theorem serial_scale (hr : 0 < r) (σ n c : Nat) :
    serialRounds σ (target n c (r^2)) ≤ 24000*units σ 8 r*(roundsLog n c)^6 := by
  obtain ⟨hl,hu,_⟩ := window_bound n (Nat.pow_pos (n := 2) hr) (roundsLog_pos n c)
  apply (serial_bound σ hl).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)).trans
  have hh := Nat.pow_le_pow_right hr (show 6 ≤ 7 by decide)
  change _ ≤ 24000*(σ*r^7)*(roundsLog n c)^6
  calc
    _ = 24000*(σ*r^6)*(roundsLog n c)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))

theorem total₂_bound (hs : 0 < σ) (hσ : σ ≤ n) (D c : Nat) :
    total₂ n σ D c ≤ 2*D + 160*units σ 2 (root n σ 2)*(roundsLog n c)^3 := by
  have h := root_spec hs hσ (show 0 < 2 by decide)
  have hh := delayed_scale hs h.pos n c
  have hp := h.units_pos
  have hu : units σ 2 (root n σ 2) = σ*root n σ 2 := by simp [units]
  have hk := Nat.le_mul_of_pos_right (units σ 2 (root n σ 2))
    (Nat.pow_pos (n := 3) (roundsLog_pos n c))
  rw [← hu] at hh
  unfold total₂ pipeline
  nlinarith only [hh,hp,hk]

theorem total₃_bound (hs : 0 < σ) (hσ : σ ≤ n) (D c : Nat) :
    total₃ n σ D c ≤ 3*D + 25000*units σ 8 (root n σ 8)*(roundsLog n c)^6 := by
  have h := root_spec hs hσ (show 0 < 8 by decide)
  let r := root n σ 8
  have hm : 0 < middle n σ r := lt_min (hs.trans_le hσ)
    (Nat.mul_pos (Nat.mul_pos (by decide) hs) (Nat.pow_pos h.pos))
  have hu : middle n σ r*r ≤ 3*units σ 8 r := by
    apply (Nat.mul_le_mul_right r (min_le_right n (3*σ*r^6))).trans
    change _ ≤ 3*(σ*r^7)
    exact le_of_eq (by ring)
  have hh := (delayed_scale hm h.pos n c).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hu) (Nat.pow_le_pow_right (roundsLog_pos n c) (by decide : 3 ≤ 6)))
  have hh' := serial_scale h.pos σ n c
  have hk := Nat.le_mul_of_pos_right (units σ 8 r) (Nat.pow_pos (n := 6) (roundsLog_pos n c))
  unfold total₃ pipeline
  unfold r at hh hk
  nlinarith only [hh,hh',h.units_pos,hk]

end RestorableShortestPaths.Distributed.Truncated
