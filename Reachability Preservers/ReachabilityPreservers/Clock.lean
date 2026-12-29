import ReachabilityPreservers.Execution
namespace ReachabilityPreservers.Service
open Finset Uniform
variable {V : Type*} [DecidableEq V] {G P : Graph V} {S : Finset V} {k b : ℕ}
  {rank : V → ℕ} {L : Logs V k}

/-- Count the extra scheduler tests when the dispatcher scans all k slots
even after short failed tasks have finished. On a failed row the clock
may run to the entire remaining potential, including idle ticks. -/
inductive Timed (P : Graph V) (S : Finset V) (rank : V → ℕ) (b : ℕ) (L : Logs V k) :
    Graph V → Uniform.Result V → ℕ → Prop
  | empty : Timed P S rank b L ∅ ⟨∅,false,0⟩ 0
  | halt {D x cost} (draw : x ∈ samples k D)
      (obs : row D P S L x = (none,cost)) :
      Timed P S rank b L D (stop D P S rank b cost) (k*energy D S)
  | step {D x cost e a t} (draw : x ∈ samples k D)
      (obs : row D P S L x = (some e,cost))
      (cont : Timed P S rank b L (D.erase e) a t) :
      Timed P S rank b L D (Uniform.add cost a) (k*scans S [] D e + t)

theorem from_samples (hs : 0 < S.card) (dag : Ranked G rank) (src : ∀ p ∈ P, p.1 ∈ S)
    (h : Compatible G S L) (m : ℕ) (len : G.card = m) :
    ∀ a ∈ simulate P S rank b L m G, ∃ t, Timed P S rank b L G a t := by
  induction m generalizing G with
  | zero =>
    intro a ha
    have z := card_eq_zero.mp len
    subst G
    rw [simulate,Multiset.mem_singleton] at ha
    subst a
    exact ⟨_,.empty⟩
  | succ m ih =>
    intro a ha
    rw [simulate,Multiset.mem_bind] at ha
    obtain ⟨x,hx,u⟩ := ha
    have draw : x ∈ samples k G := mem_val.mp hx
    have v := exact_row dag src draw hs (h G (by rfl) _ draw)
    change row G P S L x = _ at v
    cases eq : row G P S L x with
    | mk y cost =>
      rw [eq] at u
      cases y with
      | none =>
        rw [(Multiset.mem_replicate.mp u).2]
        exact ⟨_,.halt draw eq⟩
      | some e =>
        have m' : e ∈ G := by
          rw [eq] at v
          split at v
          · simp at v
          next a =>
            have j := (winner_spec G P (scans S) draw a).1
            exact (Option.some.inj (Prod.mk.inj v).1).symm ▸ j
        obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp u
        have t : (G.erase e).card = m := by have := card_erase_add_one m'; omega
        obtain ⟨v,w⟩ := ih (G := G.erase e) (fun i hi => dag i (mem_erase.mp hi).2)
          (fun D d => h D (d.trans (erase_subset _ _))) t z hz
        exact ⟨_,.step draw eq w⟩

theorem visits {a : Uniform.Result V} {t : ℕ} (tr : Timed P S rank b L G a t)
    (hs : 0 < S.card) (dag : Ranked G rank) (src : ∀ p ∈ P, p.1 ∈ S) (h : Compatible G S L) :
    t ≤ k*energy G S := by
  induction tr with
  | empty => exact Nat.zero_le _
  | halt => exact le_rfl
  | @step D x cost e a t draw obs _ ih =>
    have v := exact_row dag src draw hs (h D (by rfl) _ draw)
    change row D P S L x = _ at v
    rw [obs] at v
    have m : e ∈ D := by
      split at v
      · simp at v
      next a =>
        have j := (winner_spec D P (scans S) draw a).1
        exact (Option.some.inj (Prod.mk.inj v).1).symm ▸ j
    rw [← energy_step S m,mul_add]
    exact Nat.add_le_add_left (ih (fun i hi => dag i (mem_erase.mp hi).2)
      (fun J sub => h J (sub.trans (erase_subset _ _)))) _

variable [Fintype V]

theorem clock_bound (hs : 0 < S.card) (dag : Ranked G rank) (src : ∀ p ∈ P, p.1 ∈ S)
    (width : ∀ v, rank v < 2^b) (h : Compatible G S L)
    (a : Uniform.Result V) (ha : a ∈ simulate P S rank b L G.card G) :
    ∃ t, Timed P S rank b L G a t ∧
      (a.slow = false → a.charge + t ≤ (10*k+10*b+13)*G.card*S.card + 2*P.card) := by
  obtain ⟨t,tr⟩ := from_samples hs dag src h _ rfl a ha
  refine ⟨t,tr,fun fast => ?_⟩
  have j := (visits tr hs dag src h).trans (Nat.mul_le_mul_left _ (energy_bound G S))
  rw [same_law dag src hs b L h] at ha
  have q := ((sound dag width src hs k _ rfl a ha).2.2 fast).trans (budget_le _ _ _ _ _)
  exact (Nat.add_le_add q j).trans (by apply le_of_eq; ring)

end ReachabilityPreservers.Service
