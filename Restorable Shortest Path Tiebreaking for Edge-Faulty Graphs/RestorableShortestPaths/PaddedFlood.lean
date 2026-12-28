import RestorableShortestPaths.ClusterFlood
import RestorableShortestPaths.Sampler

/-! The proof that local flooding agrees on padded balls, and its vertex-major fair-bit realization, were first written by the independent reviewer against commit 70d6f819. They are promoted here as dependencies. The final audit checks their use in the combined protocol. -/

namespace RestorableShortestPaths.Schedule.Padding.Execution
open RestorableShortestPaths Schedule Padding Flood

variable {n q b D k : Nat} {G : Graph (Fin n)} {N : Ports n} {u v : Fin n} {p : Route (Fin n)}

theorem hops_le (hw : Walk G v u p) (hd : p.length ≤ D) (R : Nat) (i : Fin n) :
    hops G R v i ≤ hops G R u i + D := by
  by_cases h : Reach G u i
  · obtain ⟨r,hr⟩ := h.shortest
    have ht := hw.append hr.walk
    obtain ⟨l,hl⟩ := ht.reach.shortest
    have hu := hl.min _ ht
    simp only [hops,hl.distance,hr.distance,Option.getD_some,List.length_append] at *
    omega
  · have hn : ¬ Reach G v i := by
      rintro ⟨l,hl⟩
      exact h (hw.reverse.append hl).reach
    simp [hops,distance_unreachable h,distance_unreachable hn]

theorem labels_fit (N : Ports n) (b : Nat) (a : Delays n q) (v : Fin n) (t : Nat) :
    run N n (label b a) t v < (b*q.log2+1)*n :=
  (below_initial ..).trans_lt (label_bound ..)

variable [NeZero n]

def chosen (N : Ports n) (b : Nat) (a : Delays n q) (v : Fin n) : Nat :=
  run N n (label b a) (b*q.log2) v % n

theorem result (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (hscale : 2*D < b) (a : Delays n q)
    (hpad : a ∈ padded b (hops G (b*q.log2) v)) (hw : Walk G v u p) (hd : p.length ≤ D) :
    chosen N b a u = (winner b (hops G (b*q.log2) v) a).val := by
  classical
  let R := b*q.log2
  obtain ⟨j,hj,hopt⟩ := center_label b a u hN
  let i := winner b (hops G R v) a
  change chosen N b a u = i.val
  have eq : j=i := by
    by_contra he
    have hm : score b (hops G R v) a i+b ≤ score b (hops G R v) a j :=
      (Finset.mem_filter.mp hpad).2 j he
    have hb : score b (hops G R u) a j ≤ score b (hops G R u) a i := hopt i
    have h₁ := hops_le hw hd R j
    have h₂ := hops_le hw.reverse (by simpa using hd : (rev p).length ≤ D) R i
    unfold score at hm hb
    omega
  exact hj.trans (congrArg Fin.val eq)

def SameBall (G : Graph (Fin n)) (N : Ports n) (b D : Nat) (a : Delays n q) (v : Fin n) :=
  ∀ u p, Walk G v u p → p.length ≤ D → chosen N b a u = chosen N b a v

theorem actual_cover (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (hscale : 2*D < b)
    (a : Fin (16*k) → Delays n q) (ha : a ∉ shortCover b k (hops G (b*q.log2))) (v : Fin n) :
    ∃ good : Finset (Fin (16*k)), 2*k ≤ good.card ∧ ∀ i ∈ good, SameBall G N b D (a i) v := by
  classical
  refine ⟨_,cover_good ha v,?_⟩
  intro i hi u p hw hd
  have hpad := (Finset.mem_filter.mp hi).2
  exact (result hN hscale _ hpad hw hd).trans
    (result hN hscale _ hpad (.nil v) (Nat.zero_le _)).symm

def bits (n : Nat) := n.log2+2
def amps (n c : Nat) := (c+1)*(n.log2+1)

def Agree (G : Graph (Fin n)) (N : Ports n) (b D : Nat) (a : Fin (16*k) → Delays n q) :=
  ∀ v, ∃ good : Finset (Fin (16*k)), 2*k ≤ good.card ∧ ∀ i ∈ good, SameBall G N b D (a i) v

theorem full_count (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (hscale : 2*D < b) (c : Nat) :
    let K := amps n c
    let Q := 2^bits n
    let fail := fun a : Fin (16*K) → Delays n Q => ¬ Agree G N b D a
    ∀ [DecidablePred fail], (Finset.univ.filter fail).card * n^c ≤ (Q^n)^(16*K) := by
  intro K Q fail _
  classical
  have hq : 2*n ≤ Q := by
    unfold Q bits
    rw [show n.log2+2=(n.log2+1)+1 by omega,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self)
  have hk : n^c*n ≤ 2^K := by
    rw [← Nat.pow_succ,show K=(n.log2+1)*(c+1) from Nat.mul_comm ..,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
  let S := shortCover (q := Q) b K (hops G (b*Q.log2))
  have hs : Finset.univ.filter fail ⊆ S := by
    intro a ha
    by_contra hn
    exact (Finset.mem_filter.mp ha).2 (actual_cover hN hscale a hn)
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : S.card*2^K ≤ n*(Q^n)^(16*K) := cover_tail (by omega) hq K _
  apply (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [Nat.mul_assoc,Nat.mul_comm ((Q^n)^(16*K)) n]
  exact (Nat.mul_le_mul_left _ hk).trans ht

abbrev Coins (n k : Nat) := Fin n → Fin (16*k) → Fin (bits n) → Bool
def decode (z : Coins n k) : Fin (16*k) → Delays n (2^bits n) :=
  fun i x => Randomized.sampleIndex (z x i)

omit [NeZero n] in
theorem owned (z z' : Coins n k) (x : Fin n) (i : Fin (16*k)) (h : z x = z' x) :
    label b (decode z i) x = label b (decode z' i) x := by
  simp only [label,decode,h]

theorem private_coin (hN : ∀ v u, u ∈ N v ↔ G.adj v u) (hscale : 2*D < b) (c : Nat) :
    let K := amps n c
    let fail := fun z : Coins n K => ¬ Agree G N b D (decode z)
    ∀ [DecidablePred fail], (Finset.univ.filter fail).card * n^c ≤ Fintype.card (Coins n K) := by
  intro K fail _
  classical
  let Q := 2^bits n
  let miss := fun a : Fin (16*K) → Delays n Q => ¬ Agree G N b D a
  let transpose : Coins n K ≃ (Fin (16*K) → Fin n → Fin (bits n) → Bool) :=
    ⟨fun z i x => z x i,fun z x i => z i x,fun _ => rfl,fun _ => rfl⟩
  let perVertex := Equiv.arrowCongr (Equiv.refl (Fin n))
    (Equiv.ofBijective _ (Randomized.sample_bijective (bits n)))
  let E := transpose.trans (Equiv.arrowCongr (Equiv.refl (Fin (16*K))) perVertex)
  let F := Equiv.subtypeEquiv (p := fail) (q := miss) E (fun _ => Iff.rfl)
  have he : (Finset.univ.filter fail).card = (Finset.univ.filter miss).card := by
    simpa only [Fintype.card_subtype] using Fintype.card_congr F
  have hcard : Fintype.card (Coins n K) = (Q^n)^(16*K) := by
    rw [Fintype.card_congr E]
    simp [Q]
  rw [he,hcard]
  exact full_count hN hscale c


end RestorableShortestPaths.Schedule.Padding.Execution

