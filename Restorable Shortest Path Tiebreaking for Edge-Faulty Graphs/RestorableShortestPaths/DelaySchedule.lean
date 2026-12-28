import RestorableShortestPaths.DelayTail

/-!
# Shifted communication traces

Freeze the inputs and tapes of the simulated processes, independently of
the scheduler. A trace records the logical send times at each directed port.
Random delays shift all events of a process consistently. On the good draws
the serializer preserves logical rounds and sends at most once per port and
physical round. The counting bound is simultaneous over all phases and ports.
-/

namespace RestorableShortestPaths.Schedule

variable {p m d q k : Nat}
abbrev Trace (p m d : Nat) := Fin p → Fin m → Finset (Fin d)

def allowed (s : Finset (Fin d)) (q t : Nat) : Finset (Fin q) :=
  Finset.univ.filter fun x => ∃ r ∈ s, x.val + r.val = t

theorem allowed_card (s : Finset (Fin d)) (q t : Nat) : (allowed s q t).card ≤ s.card := by
  classical
  let f (x : Fin q) := t - x.val
  have h (x : Fin q) (hx : x ∈ allowed s q t) : ∃ r ∈ s, r.val = f x ∧ x.val ≤ t := by
    obtain ⟨r,hr,he⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨r,hr,by dsimp [f]; omega,by omega⟩
  have hf := Finset.card_le_card_of_injOn (s := allowed s q t) (t := s.image Fin.val) f
    (by intro x hx; obtain ⟨r,hr,he,_⟩ := h x hx; exact Finset.mem_image.mpr ⟨r,hr,he⟩)
    (by intro x hx y hy he; obtain ⟨_,_,_,hh⟩ := h x hx; obtain ⟨_,_,_,hh'⟩ := h y hy
        dsimp [f] at he; exact Fin.ext (by omega))
  exact hf.trans Finset.card_image_le

def active (s : Trace p m d) (a : Delays m q) (e : Fin p) (t : Nat) :=
  hit (fun i => allowed (s e i) q t) a

@[simp] theorem mem_active {s : Trace p m d} {a : Delays m q} {e : Fin p}
    {t : Nat} {i : Fin m} :
    i ∈ active s a e t ↔ ∃ r ∈ s e i, (a i).val + r.val = t := by
  simp [active,hit,allowed]

def bad (s : Trace p m d) (q cap : Nat) : Finset (Delays m q) :=
  Finset.univ.biUnion fun z : Fin p × Fin (d+q) =>
    excess (fun i => allowed (s z.1 i) q z.2.val) cap

@[simp] theorem mem_bad {s : Trace p m d} {a : Delays m q} {cap : Nat} :
    a ∈ bad s q cap ↔ ∃ (e : Fin p) (t : Fin (d+q)), cap ≤ (active s a e t.val).card := by
  simp [bad,excess,active]

theorem congestion_tail (s : Trace p m d) (hq : 0 < q)
    (h : ∀ e, ∑ i, (s e i).card ≤ q*k) :
    (bad s q (3*k)).card * 2^k ≤ p*(d+q)*q^m := by
  classical
  let B (z : Fin p × Fin (d+q)) := excess (fun i => allowed (s z.1 i) q z.2.val) (3*k)
  calc
    _ ≤ (∑ z, (B z).card)*2^k := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ z, (B z).card*2^k := Finset.sum_mul ..
    _ ≤ ∑ _z : Fin p × Fin (d+q), q^m := by
      apply Finset.sum_le_sum
      intro z _
      apply independent_delay_tail _ hq
      exact (Finset.sum_le_sum fun i _ => allowed_card (s z.1 i) _ _).trans (h z.1)
    _ = _ := by simp [Fintype.card_prod]

def lane (s : Trace p m d) (a : Delays m q) (e : Fin p) (t : Nat) (i : Fin m) :=
  ((active s a e t).filter (· < i)).card

def sendTime (s : Trace p m d) (a : Delays m q) (cap : Nat) (e : Fin p)
    (i : Fin m) (r : Fin d) :=
  let t := (a i).val + r.val
  t*cap + lane s a e t i

theorem lane_lt {s : Trace p m d} {a : Delays m q} {cap : Nat}
    (hg : a ∉ bad s q cap) {e : Fin p} {i : Fin m} {r : Fin d} :
    lane s a e ((a i).val+r.val) i < cap := by
  have ht : (a i).val + r.val < d+q := by omega
  have hh : (active s a e ((a i).val+r.val)).card < cap :=
    Nat.lt_of_not_ge fun h => hg (mem_bad.mpr ⟨e,⟨_,ht⟩,h⟩)
  exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset ..)) hh

theorem lane_strict {s : Trace p m d} {a : Delays m q} {e : Fin p} {t : Nat}
    {i j : Fin m} (hi : i ∈ active s a e t) (hij : i < j) :
    lane s a e t i < lane s a e t j := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1,lt_trans (Finset.mem_filter.mp hx).2 hij⟩)).mpr
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hij⟩,by simp⟩

theorem send_window {s : Trace p m d} {a : Delays m q} {cap : Nat}
    (hg : a ∉ bad s q cap) (e : Fin p) (i : Fin m) (r : Fin d) :
    let t := (a i).val + r.val
    t*cap ≤ sendTime s a cap e i r ∧ sendTime s a cap e i r < (t+1)*cap := by
  dsimp [sendTime]
  rw [Nat.succ_mul]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (lane_lt hg) _⟩

/-- A process may contact multiple neighbors in one logical round. All its
sends in an earlier logical round complete before any in a later round. -/
theorem causal {s : Trace p m d} {a : Delays m q} {cap : Nat}
    (hg : a ∉ bad s q cap) (e e' : Fin p) (i : Fin m) {r r' : Fin d} (hr : r < r') :
    sendTime s a cap e i r < sendTime s a cap e' i r' := by
  have he := send_window hg e i r
  have he' := send_window hg e' i r'
  exact he.2.trans_le ((Nat.mul_le_mul_right cap (show (a i).val+r.val+1 ≤ (a i).val+r'.val by omega)).trans he'.1)

theorem physical_injective {s : Trace p m d} {a : Delays m q} {cap : Nat}
    (hg : a ∉ bad s q cap) (e : Fin p) {i j : Fin m} {r l : Fin d}
    (hr : r ∈ s e i) (hl : l ∈ s e j)
    (he : sendTime s a cap e i r = sendTime s a cap e j l) : i = j ∧ r = l := by
  let t := (a i).val+r.val
  let u := (a j).val+l.val
  have hw := send_window hg e i r
  have hv := send_window hg e j l
  have htu : t = u := by
    apply le_antisymm <;> by_contra! hh
    · have h := Nat.mul_le_mul_right cap (Nat.succ_le_of_lt hh)
      change (u+1)*cap ≤ t*cap at h
      exact (not_lt_of_ge hw.1) (he ▸ hv.2.trans_le h)
    · have h := Nat.mul_le_mul_right cap (Nat.succ_le_of_lt hh)
      change (t+1)*cap ≤ u*cap at h
      exact (not_lt_of_ge hv.1) (he ▸ hw.2.trans_le h)
  have hi : i ∈ active s a e t := mem_active.mpr ⟨r,hr,rfl⟩
  have hj : j ∈ active s a e t := mem_active.mpr ⟨l,hl,htu.symm⟩
  change t*cap + lane s a e t i = u*cap + lane s a e u j at he
  rw [← htu] at he
  have hsame := Nat.add_left_cancel he
  have hij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((lane_strict hi h).ne hsame)
    · exact h
    · exact False.elim ((lane_strict hj h).ne hsame.symm)
  refine ⟨hij,?_⟩
  subst j
  exact Fin.ext (Nat.add_left_cancel htu)

theorem whp {n c : Nat} (s : Trace p m d) (hq : 0 < q)
    (h : ∀ e, ∑ i, (s e i).card ≤ q*k) (he : p*(d+q)*n^c ≤ 2^k) :
    (bad s q (3*k)).card * n^c ≤ q^m := by
  by_cases hz : p*(d+q) = 0
  · have hs := congestion_tail s hq h
    rw [hz, Nat.zero_mul] at hs
    have htwo : 0 < 2^k := by positivity
    rcases mul_eq_zero.mp (Nat.eq_zero_of_le_zero hs) with h' | h'
    · simp [h']
    · omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  calc
    _ = (bad s q (3*k)).card * (p*(d+q)*n^c) := by ring
    _ ≤ (bad s q (3*k)).card * 2^k := Nat.mul_le_mul_left _ he
    _ ≤ _ := congestion_tail s hq h

end RestorableShortestPaths.Schedule
