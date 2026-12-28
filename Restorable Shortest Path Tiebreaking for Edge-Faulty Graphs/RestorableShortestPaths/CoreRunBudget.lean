import RestorableShortestPaths.CoreLaunch

/-!
# Combined bandwidth and round budget including discovery

The discovery experiment runs before the main searches. In addition
to the geometric trials it uses one bound-length flood for n and one
bound-plus-source-count pipeline. The private edge setup is paid only
once, in total₂ or total₃.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Local Discovery

variable {n i D c σ r q : Nat} {G : Graph (Fin n)} {P : Neighbors n} {o : Fin n}

structure Channels (n c q : Nat) : Prop where
  initial : Bandwidth n (c+5)
  setup : (27+2*(c+5))*n.log2 ≤ allowance n c
  later : WireLimit n c (distanceSize n (c+5)) q
  discovery : 3*n.log2 ≤ allowance n c
  bit : 1 ≤ allowance n c

theorem channels (hn : 2 ≤ n) (hs : 0 < σ) (hσ : σ ≤ n) (r c : Nat) :
    Channels n c (delaySize σ (target n c r)) := by
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have hh : 3*n.log2 ≤ allowance n c := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hb,hw⟩ := allowance_setup hn c
  exact ⟨hb,hw,wire_limit hn (delay_small hn hs hσ (min_le_right ..)) c,hh,by omega⟩

def delay₂ (n σ c : Nat) := delaySize σ (target n c (root n σ 2))

def delay₃ (n σ c : Nat) :=
  let r := root n σ 8
  delaySize (middle n σ r) (target n c r)

theorem channels₃ (hn : 2 ≤ n) (hs : 0 < σ) (hσ : σ ≤ n) (c : Nat) :
    Channels n c (delay₃ n σ c) := by
  have h := root_spec hs hσ (show 0 < 8 by decide)
  have hm : 0 < middle n σ (root n σ 8) := lt_min (hs.trans_le hσ)
    (Nat.mul_pos (Nat.mul_pos (by decide) hs) (Nat.pow_pos h.pos))
  exact channels hn hm (min_le_left ..) _ c

def startRounds (σ i : Nat) := expense i + (2*2^i) + (2*2^i + σ)
def rounds₂ (n σ c i : Nat) := startRounds σ i + total₂ n σ (2*2^i) c
def rounds₃ (n σ c i : Nat) := startRounds σ i + total₃ n σ (2*2^i) c

def Timed (n σ D c a b K rounds : Nat) : Prop :=
  ∃ z, rounds ≤ 72*D+z ∧ z^a ≤ (K*(roundsLog n c)^b*2^a)^a*n^(a-1)*σ

theorem discovery_cost (h : Bounds G P o D i) (hd : 0 < D) (σ : Nat) :
    startRounds σ i + 3*(2*2^i) ≤ 72*D + σ := by
  have hr := h.rounds
  have hs := h.size
  unfold startRounds
  omega

theorem timed₂ (h : Bounds G P o D i) (hd : 0 < D) (hs : 0 < σ) (hσ : σ ≤ n) (c : Nat) :
    Timed n σ D c 2 3 161 (rounds₂ n σ c i) := by
  have hh := root_spec hs hσ (show 0 < 2 by decide)
  let u := units σ 2 (root n σ 2)
  let k := roundsLog n c
  have hv : σ ≤ u*k^3 := hh.source_units.trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (roundsLog_pos n c)))
  have ht := total₂_bound hs hσ (2*2^i) c
  have hb := discovery_cost h hd σ
  refine ⟨161*k^3*u,?_,hh.powered (Nat.le_refl _)⟩
  unfold rounds₂
  unfold k u at *
  nlinarith only [hv,ht,hb,Nat.zero_le (2^i)]

theorem timed₃ (h : Bounds G P o D i) (hd : 0 < D) (hs : 0 < σ) (hσ : σ ≤ n) (c : Nat) :
    Timed n σ D c 8 6 25001 (rounds₃ n σ c i) := by
  have hh := root_spec hs hσ (show 0 < 8 by decide)
  let u := units σ 8 (root n σ 8)
  let k := roundsLog n c
  have hv : σ ≤ u*k^6 := hh.source_units.trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (roundsLog_pos n c)))
  have ht := total₃_bound hs hσ (2*2^i) c
  have hb := discovery_cost h hd σ
  refine ⟨25001*k^6*u,?_,hh.powered (Nat.le_refl _)⟩
  unfold rounds₃
  unfold k u at *
  nlinarith only [hv,ht,hb]

end RestorableShortestPaths.Distributed.Truncated
