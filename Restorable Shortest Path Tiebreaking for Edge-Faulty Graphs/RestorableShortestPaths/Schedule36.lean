import RestorableShortestPaths.CoreLemma36
import RestorableShortestPaths.NetworkSchedule

/-! Source IDs in the cited scheduler. One local membership bit initializes
each processor. An inactive ID has no broadcasts and incurs no congestion. -/
namespace RestorableShortestPaths.Distributed.Schedule36
open Schedule
variable {n bits d : Nat} {G : Graph (Fin n)} {w : Arc (Fin n) → Int}
  {π : Scheme (Fin n)} {net : Inputs n} {A : Padding.Flood.Ports n}

def alphabet (n bits : Nat) := n * ((n+1) * 2^bits)

def pack (p : Packet n bits) : Fin (alphabet n bits) :=
  finProdFinEquiv (p.source,finProdFinEquiv (p.hops,p.weight))

def unpack (p : Fin (alphabet n bits)) : Packet n bits :=
  let h := (@finProdFinEquiv n ((n+1)*2^bits)).symm p
  let z := (@finProdFinEquiv (n+1) (2^bits)).symm h.2
  ⟨h.1,z.1,z.2⟩

theorem inverse (p : Packet n bits) : unpack (pack p) = p := by simp [unpack,pack]

def jobs (net : Inputs n) (bits : Nat) (mark : Fin n → Bool) :
    BlackBox.Program n n (Row n) (Fin (alphabet n bits)) where
  start s x := start x (mark x && decide (x = s))
  send _ k _ _ r := (emit bits k r).map pack
  update _ _ x r recv := advance (net x) r (fun y => (recv y).map unpack)

def active (S : Finset (Fin n)) (s : Fin n) : Finset (Fin n) := if s ∈ S then {s} else ∅

theorem standalone (hn : Incoming G w net) (ha : ∀ v u, u ∈ A v ↔ G.adj v u)
    (S : Finset (Fin n)) (s : Fin n) (k : Nat) :
    BlackBox.alone (jobs net bits (fun x => decide (x ∈ S))) A s k =
      run net bits (active S s) k := by
  induction k with
  | zero =>
    funext x
    by_cases h : x = s
    · subst x; by_cases hs : s ∈ S <;> simp [BlackBox.alone,jobs,run,active,hs]
    · by_cases hs : s ∈ S <;> simp [BlackBox.alone,jobs,run,active,hs,h]
  | succ k ih =>
    funext x
    rw [BlackBox.alone, ih, run]
    simp only [jobs]
    apply advance_local
    rintro ⟨u,z⟩ hu
    have hmem := (ha x u).mpr (G.symm ((hn x u z).mp hu).1)
    simp only [ite_eq_left hmem]
    cases emit bits k (run net bits (active S s) k u) <;> simp [inverse]

theorem load (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (ha : ∀ v u, u ∈ A v ↔ G.adj v u) (S : Finset (Fin n)) (u v : Fin n) (d : Nat) :
    (∑ i, (Private.trace (jobs net bits (fun x => decide (x ∈ S))) A d u v i).card) ≤ S.card := by
  have each (i : Fin n) :
      (Private.trace (jobs net bits (fun x => decide (x ∈ S))) A d u v i).card ≤
      (active S i).card := by
    apply le_trans _ (per_port hg hn hf (active S i) u d)
    apply Finset.card_le_card_of_injOn Fin.val _ (Fin.val_injective.injOn)
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.isLt,?_⟩
    have h := (Finset.mem_filter.mp ht).2
    rw [standalone hn ha] at h
    simpa only [jobs,broadcast,live_eq,Option.isSome_map] using h
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => each i)
  simp [active,apply_ite Finset.card]

theorem fits_payload (b : Nat) (h : bits ≤ b * Parameters.ell n) :
    alphabet n bits ≤ 2^((b+2)*Parameters.ell n) := by
  have hn : n+1 ≤ 2^Parameters.ell n := Nat.lt_log2_self
  unfold alphabet
  rw [Nat.add_mul b 2, Nat.pow_add, Nat.mul_comm 2 (Parameters.ell n), Nat.pow_mul 2 (Parameters.ell n), pow_two]
  calc
    _ ≤ 2^Parameters.ell n * (2^Parameters.ell n * 2^(b*Parameters.ell n)) := by
      gcongr; omega
    _ = _ := by ring

open Parameters in
/-- Compose the original source SPTs with the private scheduler. The output at
processor v for source s is read from its own final state for job ID s. -/
theorem scheduled [NeZero n] (hg : Generated G w π) (hn : Incoming G w net)
    (hf : Fits G w π bits) (ha : ∀ v u, u ∈ A v ↔ G.adj v u)
    (hsize : 2 ≤ n) (S : Finset (Fin n)) (c b : Nat)
    (hb : bits ≤ b * ell n) (hd : Diameter G d) (hpos : 0 < d) (hpoly : d ≤ n^3) :
    let B := jobs net bits (fun x => decide (x ∈ S))
    let k := degree n 3 c
    let width := rawWidth n n 3 c S.card
    ∃ bad : Finset (Private.Draw n k width c),
      bad.card*n^c ≤ Fintype.card (Private.Draw n k width c) ∧
      setup n 3 c d ≤ 32*(c+2)*(c+3+25)*d*(ell n)^2 ∧
      3*k*(d+buckets n 3 c S.card+1) ≤ 48*S.card+9*(c+3+12)*d*ell n ∧
      (∀ x : Fin (n*d) × Option (Fin (alphabet n bits)),
        (Wire.encode x).length ≤ (2*3+(b+2)+2)*ell n) ∧
      ∀ x ∉ bad, ∀ (s v : Fin n),
        let T := Setup.physical (m := n) A x d
        setup n 3 c d+3*k*(T s v d) ≤ slots n 3 c d S.card ∧
        BlackBox.localState B A (Wire.run B A T d (3*k) (T s v d)) s v d s =
          reference G w π S v s := by
  intro B k width
  have hm : n ≤ n^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)
  have hc : S.card ≤ n^3 := (show S.card ≤ n by simpa using S.card_le_univ).trans hm
  obtain ⟨bad,prob,pre,exec,_,wire,_,ok⟩ :=
    theorem35 A ha hsize B c 3 (b+2) S.card d hm hpoly hc hpos
      (fits_payload b hb) (fun u v _ => load hg hn hf ha S u v d)
  refine ⟨bad,prob,pre,exec,wire,?_⟩
  intro x hx s v
  refine ⟨(ok x hx s v).1,?_⟩
  have h1 : (active S s).card ≤ 1 := by unfold active; split <;> simp
  rw [(ok x hx s v).2, standalone hn ha, run_exact hg hn hf hd _ (by omega)]
  apply Option.ext
  intro a
  rw [reference_iff,reference_iff]
  by_cases h : s ∈ S <;> simp [active,h]

#print axioms scheduled

/-- With a common scale, each summand uses at most b bits. The running
sum on any shortest path has fewer than n summands. -/
theorem scaled_fits (hg : Generated G w π) (b : Nat)
    (hw : ∀ e, G.adj e.1 e.2 → 0 ≤ w e ∧ w e < (2 : Int)^b) :
    Fits G w π (b + Parameters.ell n) := by
  have aux (p : Route (Fin n)) (h : ∀ e ∈ p, G.adj e.1 e.2) :
      0 ≤ cost w p ∧ cost w p ≤ (2 : Int)^b * p.length := by
    induction p with
    | nil => simp
    | cons e p ih =>
      obtain ⟨h1,h2⟩ := hw e (h e (by simp))
      obtain ⟨h3,h4⟩ := ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))
      simp only [cost,List.length_cons,Int.natCast_add,Int.natCast_one,
        Int.mul_add,Int.mul_one]
      omega
  intro s x hr
  have hp := (hg.hit hr).shortest
  obtain ⟨h1,h2⟩ := aux (π s x) (fun _ he => hp.walk.mem_adj he)
  have hl := List.Nodup.length_le_card hp.simple
  simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Fintype.card_fin] at hl
  have hlen : ((π s x).length : Int) < 2^Parameters.ell n := by
    have h : (π s x).length < 2^Parameters.ell n :=
      lt_trans (by omega : (π s x).length < n) Nat.lt_log2_self
    exact_mod_cast h
  rw [Int.pow_add]
  exact ⟨h1,h2.trans_lt (Int.mul_lt_mul_of_pos_left hlen (Int.pow_pos (by decide)))⟩

open Local Schedule.Parameters in
/-- On each good edge draw, the actual scheduled local rows give the
claimed one-fault preserver, simultaneously for all allowed deletions. -/
theorem preserver [NeZero n] {m c : Nat} {edge : Fin m → Arc (Fin n)} {P : Neighbors n}
    (h : Presentation G (List.ofFn edge)) (ho : Increasing edge) (hp : Input G P)
    (ha : ∀ v u, u ∈ A v ↔ G.adj v u)
    (hsize : 2 ≤ n) (S : Finset (Fin n)) (a : Draws n m c) (good : Good G edge a)
    (hd : Diameter G d) (hpos : 0 < d) (hpoly : d ≤ n^3) :
    let B := jobs (Local.setup P (distribute edge a)) (distanceSize n c) (fun x => decide (x ∈ S))
    let k := degree n 3 c
    let width := rawWidth n n 3 c S.card
    ∃ bad : Finset (Private.Draw n k width c),
      bad.card*n^c ≤ Fintype.card (Private.Draw n k width c) ∧
      Parameters.setup n 3 c d ≤ 32*(c+2)*(c+3+25)*d*(ell n)^2 ∧
      3*k*(d+buckets n 3 c S.card+1) ≤ 48*S.card+9*(c+3+12)*d*ell n ∧
      ∀ x ∉ bad,
        let T := Setup.physical (m := n) A x d
        let out := fun v s => BlackBox.localState B A
          (Wire.run B A T d (3*k) (T s v d)) s v d s
        (∀ s v, Parameters.setup n 3 c d+3*k*(T s v d) ≤ slots n 3 c d S.card) ∧
        (selected out).card ≤ S.card*n ∧ Preserver G (graphOf (selected out)) S S 1 := by
  intro B k width
  obtain ⟨ρ,hρ⟩ := ATW.generate good
  obtain ⟨hr,_,hc,hrst⟩ := theorem19 good hρ
  have hg : Generated G (weight edge a) (ρ []) := hρ [] (by simp [Valid]) (by simp)
  have hb : distanceSize n c ≤ (20+2*c)*ell n :=
    (small hsize c).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  obtain ⟨bad,prob,pre,exec,_,ok⟩ := scheduled hg (incoming h ho hp a)
    (fits a (edge_cap h) hg) ha hsize S c _ hb hd hpos hpoly
  refine ⟨bad,prob,pre,exec,?_⟩
  intro x hx T out
  refine ⟨fun s v => (ok x hx s v).1,?_⟩
  have he : out = reference G (weight edge a) (ρ []) S :=
    funext fun v => funext fun s => (ok x hx s v).2
  rw [he,selected_reference hg]
  exact ⟨count_zero G ρ S,theorem31_correct (f := 0) hr hc hrst S⟩

#print axioms scaled_fits
#print axioms preserver
end RestorableShortestPaths.Distributed.Schedule36
