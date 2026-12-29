import ReachabilityPreservers.Bounded
namespace ReachabilityPreservers.Thin
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G H P : Graph V}
  {w : Level V} {j b : ℕ}

/-- A run executes a single branch of the sampling law. The two final
indices count draws and the peak number of tickets in one pool. -/
inductive Path (G P : Graph V) (k b r : ℕ) :
    ℕ → ℕ → Level V → Graph V → ℕ → ℕ → Prop
  | stop {i f u A x} (drawn : x ∈ space G u b i r)
      (eq : inspect G P k b u (draw x) = .inl A) :
      Path G P k b r i (f+1) u A ((i+1)*r)
        (pool u G ((i+1)*2^b-weight u G)).card
  | step {i f u A C x calls peak} (drawn : x ∈ space G u b i r)
      (eq : inspect G P k b u (draw x) = .inr C)
      (tail : Path G P k b r (i+1) f (raiseOn u C) A calls peak) :
      Path G P k b r i (f+1) u A ((i+1)*r+calls)
        (max (pool u G ((i+1)*2^b-weight u G)).card peak)

theorem trace (k r f : ℕ) (opt : Preserves G H P) (a : State G H b j w)
    (time : G.card*b < j+f) (A : Graph V) (h : A ∈ law G P k b r j f w) :
    ∃ calls peak, Path G P k b r j f w A calls peak ∧
      calls ≤ f*((j+f)*r) ∧ peak ≤ (j+f)*2^b := by
  induction f generalizing j w with
  | zero =>
    have t := a.limit.trans (Nat.mul_le_mul_right b (card_le_card opt.1))
    omega
  | succ f ih =>
    rw [law,Multiset.mem_bind] at h
    obtain ⟨x,m,u⟩ := h
    have dx : x ∈ space G w b j r := mem_val.mp m
    have t := inspect_spec (k := k) a opt dx
    have le : j+1 ≤ j+(f+1) := by omega
    have p : (pool w G ((j+1)*2^b-weight w G)).card ≤ (j+(f+1))*2^b := by
      rw [pool_card,Nat.add_sub_of_le a.capacity]
      exact Nat.mul_le_mul_right _ le
    split at u
    next z =>
      rw [(Multiset.mem_replicate.mp u).2]
      exact ⟨_,_,.stop dx z,(Nat.mul_le_mul_right _ le).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),p⟩
    next z =>
      rw [z] at t
      obtain ⟨calls,peak,v,c,y⟩ := ih t (by omega) u
      rw [show j+1+f = j+(f+1) by omega] at c y
      refine ⟨_,_,.step dx z v,?_,max_le p y⟩
      rw [Nat.succ_mul f,add_comm (f*_)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ le) c

theorem cap_log {n : ℕ} (hn : 0 < n) : bits n ≤ n ∧ 2^levels n ≤ 4*n^2 := by
  have u := Nat.pow_log_le_self 2 hn.ne'
  have a : bits n ≤ 2^Nat.log 2 n := Nat.lt_two_pow_self
  refine ⟨a.trans u,?_⟩
  unfold levels bits
  rw [mul_comm,pow_mul,pow_succ]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 u) 2).trans (by apply le_of_eq; ring)

variable [Nonempty V]

theorem sample_cost (G P : Graph V) (k c : ℕ) (hk : k ≤ Fintype.card V)
    (A : Graph V) (m : A ∈ sample G P k c) :
    let n := Fintype.card V
    let f := G.card*levels n+1
    ∃ calls peak, Path G P k (levels n) (block n k c) 0 f (fun _ => 0) A calls peak ∧
      calls ≤ 9*(c+7)*n^7 ∧ peak ≤ 12*n^5 := by
  let n := Fintype.card V
  let f := G.card*levels n+1
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨log,slots⟩ := cap_log hn
  have z : G.card ≤ 2^levels n := by
    apply (cap G).trans
    rw [levels,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le _
  have opt : Preserves G G P := ⟨by rfl,fun _ _ => id⟩
  obtain ⟨calls,peak,path,d,p⟩ := trace k (block n k c) f opt (initial z G)
    (by unfold f; omega) A m
  rw [zero_add] at d p
  have ff : f ≤ 3*n^3 := by
    have t := Nat.mul_le_mul (cap G) (Nat.mul_le_mul_left 2 log)
    change G.card*(2*bits n)+1 ≤ _
    apply (Nat.add_le_add_right t 1).trans
    have v : 1 ≤ n^3 := Nat.pow_pos hn
    nlinarith
  have br : block n k c ≤ (c+7)*n := by
    apply (Nat.add_le_add hk (Nat.mul_le_mul_left (c+6) log)).trans
    exact le_of_eq (by ring)
  refine ⟨calls,peak,path,?_,?_⟩
  · exact (d.trans (Nat.mul_le_mul ff (Nat.mul_le_mul ff br))).trans (by apply le_of_eq; ring)
  exact (p.trans (Nat.mul_le_mul ff slots)).trans (by apply le_of_eq; ring)

end ReachabilityPreservers.Thin
