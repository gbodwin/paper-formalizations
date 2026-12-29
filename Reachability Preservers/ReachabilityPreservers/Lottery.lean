import ReachabilityPreservers.Accounting

namespace ReachabilityPreservers.Uniform
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {G P : Graph V} {S : Finset V} {rank : V → ℕ} {b k : ℕ}

structure Result (V : Type*) where
  graph : Graph V
  slow : Bool
  charge : ℕ

def add (u : ℕ) (r : Result V) := { r with charge := u + r.charge }

def rare (Y : Multiset (Result V)) := (Y.filter fun r => r.slow = true).card

omit [DecidableEq V] in
theorem rare_add (Y : Multiset (Result V)) (u : ℕ) :
    rare (Y.map (add u)) = rare Y := by
  rw [rare,Multiset.filter_map,Multiset.card_map]
  rfl

omit [DecidableEq V] in
theorem rare_rep (a : Result V) (h : a.slow = false) (n : ℕ) :
    rare (Multiset.replicate n a) = 0 := by
  apply Multiset.card_eq_zero.mpr
  apply Multiset.filter_eq_nil.mpr
  intro z hz
  rw [(Multiset.mem_replicate.mp hz).2,h]
  decide

/-- A sampling row had no success. Compute a certificate on the current graph.
If the certificate is too small, finish with one-pass pruning. -/
noncomputable def finish (G P : Graph V) (S : Finset V) (rank : V → ℕ) (b : ℕ)
    (x : Fin k → V × V) : Result V :=
  let cost := failedCharge G S x + auditCharge G P rank b S
  if G.card ≤ 2*(Jump.detect G P rank b S).card then ⟨G,false,cost⟩
  else ⟨prune P G.toList G,true,cost⟩

/-- Denotational semantics. A bind draws one uniform row. Replication pads
early exits, so each occurrence at the root has identical weight. -/
noncomputable def law (P : Graph V) (S : Finset V) (rank : V → ℕ) (b k : ℕ) :
    ℕ → Graph V → Multiset (Result V)
  | 0, G => {⟨G,false,0⟩}
  | m+1, G => (samples k G).val.bind fun x =>
    if h : failed G P x then Multiset.replicate (mass k m) (finish G P S rank b x)
    else
      let e := winner G P (scans S) x h
      (law P S rank b k m (G.erase e)).map (add (raceCharge G S x e))

theorem law_card (P : Graph V) (S : Finset V) (rank : V → ℕ) (b k m : ℕ)
    (G : Graph V) (size : G.card = m) :
    (law P S rank b k m G).card = mass k m := by
  induction m generalizing G with
  | zero => simp [law,mass]
  | succ m ih =>
    rw [law,Multiset.card_bind,← sum_eq_multiset_sum]
    have eq : mass k (m+1) = ∑ _x ∈ samples k G, mass k m := by
      rw [sum_const,Nat.nsmul_eq_mul,samples_card,size,mass]
    rw [eq]
    apply sum_congr rfl
    intro x hx
    simp only [Function.comp_apply]
    split
    · exact Multiset.card_replicate _ _
    next h =>
      rw [Multiset.card_map]
      apply ih
      rw [card_erase_of_mem (winner_spec _ _ (scans S) hx h).1,size]
      rfl

omit [DecidableEq V] in
theorem rare_bind {α : Type*} (A : Finset α) (f : α → Multiset (Result V)) :
    rare (A.val.bind f) = ∑ x ∈ A, rare (f x) := by
  rw [rare,Multiset.filter_bind,Multiset.card_bind,sum_eq_multiset_sum]
  rfl

theorem chance (dag : Ranked G rank) (width : ∀ v, rank v < 2^b)
    (src : ∀ p ∈ P, p.1 ∈ S) (k m : ℕ) (size : G.card = m) :
    2^k * rare (law P S rank b k m G) ≤ m * mass k m := by
  induction m generalizing G with
  | zero => simp [law,rare]
  | succ m ih =>
    let bad := fun x : Fin k → V × V => failed G P x ∧ 2*(blocked G P).card < G.card
    have h : 2^k * ((samples k G).filter bad).card ≤ (samples k G).card := by
      by_cases t : 2*(blocked G P).card < G.card
      · have e : (samples k G).filter bad = (samples k G).filter (failed G P) := by ext x; simp [bad,t]
        rw [e,failed_count,samples_card,← mul_pow]
        exact Nat.pow_le_pow_left t.le _
      · simp [bad,t]
    rw [law,rare_bind,mul_sum]
    calc
      _ ≤ ∑ x ∈ samples k G, ((if bad x then 2^k * mass k m else 0) + m*mass k m) := by
        refine sum_le_sum fun x hx => ?_
        split
        next f =>
          by_cases t : bad x
          · rw [ite_eq_left t]
            have u := Multiset.card_le_card (Multiset.filter_le
              (fun r : Result V => r.slow = true)
              (Multiset.replicate (mass k m) (finish G P S rank b x)))
            rw [Multiset.card_replicate] at u
            exact (Nat.mul_le_mul_left _ u).trans (Nat.le_add_right _ _)
          have z : (finish G P S rank b x).slow = false := by
            have z : G.card ≤ 2*(blocked G P).card := le_of_not_gt fun v => t ⟨f,v⟩
            simp [finish,(Jump.detect_spec dag width S src).1,z]
          rw [rare_rep _ z]
          simp
        next f =>
          rw [rare_add]
          apply le_trans _ (Nat.le_add_left _ _)
          apply ih (fun e he => dag e (mem_erase.mp he).2)
          rw [card_erase_of_mem (winner_spec G P (scans S) hx f).1,size]
          rfl
      _ = 2^k * ((samples k G).filter bad).card * mass k m +
          (samples k G).card * (m * mass k m) := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const]
        simp only [Nat.nsmul_eq_mul]
        ring
      _ ≤ (samples k G).card * mass k m + (samples k G).card * (m * mass k m) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
      _ = _ := by rw [samples_card,size,mass]; ring

variable [Fintype V]

theorem sound (dag : Ranked G rank) (width : ∀ v, rank v < 2^b)
    (src : ∀ p ∈ P, p.1 ∈ S) (hs : 0 < S.card) (k m : ℕ) (size : G.card = m)
    (a : Result V) (ha : a ∈ law P S rank b k m G) :
    Preserves G a.graph P ∧ a.graph.card ≤ 2*RP V P.card S.card ∧
      (a.slow = false → a.charge ≤ budget G P b k S) := by
  induction m generalizing G a with
  | zero =>
    rw [law,Multiset.mem_singleton] at ha
    subst a
    exact ⟨⟨by rfl,fun _ _ => id⟩,size.le.trans (Nat.zero_le _),fun _ => Nat.zero_le _⟩
  | succ m ih =>
    rw [law,Multiset.mem_bind] at ha
    obtain ⟨x,hx,h⟩ := ha
    split at h
    next f =>
      have eq := (Multiset.mem_replicate.mp h).2
      subst a
      unfold finish
      simp only
      split
      next cert =>
        rw [(Jump.detect_spec dag width S src).1] at cert
        refine ⟨⟨by rfl,fun _ _ => id⟩,cert.trans (Nat.mul_le_mul_left _ (blocked_le G P S src)),
          fun _ => Nat.add_le_add ?_ (audit_le dag width src)⟩
        exact (failed_le hs x hx).trans (by gcongr; omega)
      next =>
        obtain ⟨p,t⟩ := decremental G P
        exact ⟨p,(minimal_rp t S src).trans (by omega),fun h => by contradiction⟩
    next f =>
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨e,p,_⟩ := winner_spec G P (scans S) hx f
      obtain ⟨r,z,c⟩ := ih (fun _ w => dag _ (mem_erase.mp w).2)
        (by rw [card_erase_of_mem e,size]; rfl) y hy
      exact ⟨p.trans r,z,fun q => (Nat.add_le_add_left (c q) _).trans (pay e hs x)⟩

end ReachabilityPreservers.Uniform
