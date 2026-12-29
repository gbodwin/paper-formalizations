import LightEFTSpanners.CorrectedStoredRun

/-! The same program pays the stored-data costs and returns the original
records on every tape. The per-tape bound includes rejected words. -/
namespace LightEFTSpanners.Raw.Binary
open Fair Hosts StoredForestHosts CorrectedRuntime
variable {n b q : ℕ}

private theorem add_cost {bits bitCap base enc ctl encSlots ctlSlots fee bound : ℕ}
    (hb : bits ≤ bitCap) (he : enc = encSlots*fee) (hc : ctl ≤ ctlSlots*fee)
    (hs : base + encSlots + ctlSlots ≤ bound) :
    bits + base*fee + enc + ctl ≤ bitCap + bound*fee := by
  apply (Nat.add_le_add_left hc (bits + base*fee + enc)).trans
  rw [he,add_assoc,add_assoc,← add_mul,← add_mul]
  exact Nat.add_le_add hb (Nat.mul_le_mul_right _ (by omega))

set_option maxHeartbeats 1000000 in
theorem execute_spec {xs : List (Row n)} (hv : Valid xs) (he : Encoded xs b)
    (z : SeedData n) (hz : seedOK xs q z) (es : Forests n (q+1)) (l : ℕ)
    (hl : ∀ i, (es i).length ≤ l) (hq : q+1 ≤ n)
    (f h k s : ℕ) (eps : ℚ) (hf : f ≤ n) (hk : k < 2^b) (heps : Fits b eps)
    (x : Words xs z es f s) :
    let r := execute xs b z es f h k s eps x
    let ref := controller xs hv z es f h k s eps
    r.accepted = ref.ok x ∧ r.rows = (ref.value x).rows ∧
      r.work ≤ afterProducers n xs.length b s l := by
  let _ := finiteIndex es
  let _ := indexEq es
  let L := order xs z
  let a := (decode (Index es) f (reps n (s+1)) (wordWidth n f s (Index es) L.length) L).value x
  have hd : L.Nodup := (raw_seed_spec hv hz).2.2.2.2.nodup
  obtain ⟨ho,ht,hprep⟩ := prepareTape_spec he.1 es f L hd x
  obtain ⟨hr,hc⟩ := loop_spec hv he hk heps (seedKeys xs z).toFinset h
    (eligible es) (host es) a (indices es) (indices_nodup es) L
  let W := Binary.width n b
  let active := loop W (reps n (s+1)) h (initial xs z) (weights (weight xs))
    (encode (introStretch eps k)) (prepareTape b f es L x).2.1
  have ha : active = loop W (reps n (s+1)) h (flags (seedKeys xs z).toFinset)
      (weights (weight xs)) (encode (introStretch eps k))
      (frames (indices es) (eligible es) (host es) a L) := by
    unfold active
    rw [ht,initial_eq]
  refine ⟨ho,?_,?_⟩
  · change extract xs active.1 = _
    rw [ha,hr,extract_flags]
    rfl
  · have hc' : active.2 ≤ loopSlots n (reps n (s+1)) (indices es).length L.length *
        arithmeticFee W := ha.symm ▸ hc
    exact add_cost (tape_bound xs z es f s hq hf) hprep hc' (slots_bound xs z es s l hq hl)

end LightEFTSpanners.Raw.Binary
