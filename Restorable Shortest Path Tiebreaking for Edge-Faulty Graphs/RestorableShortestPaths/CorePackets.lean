import RestorableShortestPaths.CoreRanks

/-!
# A synchronous, local, one-packet-per-port algorithm

A node starts with its own identifier, a source-membership bit and the
incoming directed weights of its incident edges. During a slot it chooses
at most one source by its local ranking rule. Its broadcast contains a
source identifier, hop count and scaled distance. Receiver ports supply
the parent identifier. The receiver never needs an entire path or the
rest of the graph. The same local program is used at every vertex.
-/

namespace RestorableShortestPaths.Distributed

structure Packet (n bits : Nat) where
  source : Fin n
  hops : Fin (n+1)
  weight : Fin (2^bits)
  deriving Repr, DecidableEq

variable {n k bits : Nat} {s t x y : Fin n} {a b : Label n} {p : Packet n bits}
   {r q : Row n} {L : List (Label n)}

def packet (bits : Nat) (s : Fin n) (a : Label n) : Packet n bits :=
  ⟨s,⟨a.hops % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,
     ⟨a.weight.toNat % 2^bits,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩⟩

def due (r : Row n) (k : Nat) (s : Fin n) : Bool :=
  match r s with
  | none => false
  | some a => decide (slot r s a = k)

def emit (bits k : Nat) (r : Row n) : Option (Packet n bits) :=
  match (List.finRange n).find? (due r k) with
  | none => none
  | some s => (r s).map (packet bits s)

theorem due_iff : due r k s = true ↔ ∃ a, r s = some a ∧ slot r s a = k := by
  cases ha : r s <;> simp [due,ha]

theorem emit_iff : emit bits k r = some p ↔
    ∃ s a, r s = some a ∧ slot r s a = k ∧ p = packet bits s a := by
  unfold emit
  cases he : (List.finRange n).find? (due r k) with
  | none =>
    constructor
    · intro h; contradiction
    · rintro ⟨s,a,hs,hk,_⟩
      exact False.elim ((List.find?_eq_none.mp he) s (List.mem_finRange s)
        (due_iff.mpr ⟨_,hs,hk⟩))
  | some t =>
    obtain ⟨b,hb,hk⟩ := due_iff.mp (List.find?_some he)
    simp only [hb,Option.map_some,Option.some.injEq]
    constructor
    · exact fun hp => ⟨_,_,hb,hk,hp.symm⟩
    · rintro ⟨s,a,hs,hl,rfl⟩
      have hst := slot_unique hs hb (hl.trans hk.symm)
      subst t
      have hab := Option.some.inj (hs.symm.trans hb)
      subst b
      rfl

theorem Current.emit_iff (h : Current r q k) : emit bits k r = some p ↔
    ∃ s a, q s = some a ∧ slot q s a = k ∧ p = packet bits s a := by
  rw [Distributed.emit_iff]
  constructor
  · rintro ⟨s,a,hs,hk,hp⟩
    obtain ⟨h₁,h₂⟩ := h.agree.mp ⟨hs,hk⟩
    exact ⟨s,a,h₁,h₂,hp⟩
  · rintro ⟨s,a,hs,hk,hp⟩
    obtain ⟨h₁,h₂⟩ := h.agree.mpr ⟨hs,hk⟩
    exact ⟨s,a,h₁,h₂,hp⟩

def best : List (Label n) → Option (Label n)
  | [] => none
  | a::l =>
    match best l with
    | none => some a
    | some b => if a.weight ≤ b.weight then some a else some b

theorem best_mem (he : best L = some a) : a ∈ L := by
  induction L with
  | nil => contradiction
  | cons b l ih =>
    rw [best] at he
    split at he
    · exact List.mem_cons.mpr (Or.inl (Option.some.inj he).symm)
    · rename_i c hc
      split at he
      · exact List.mem_cons.mpr (Or.inl (Option.some.inj he).symm)
      · exact List.mem_cons_of_mem _ (ih (hc.trans he))

theorem best_le (h : a ∈ L) : ∃ b, best L = some b ∧ b.weight ≤ a.weight := by
  induction L with
  | nil => contradiction
  | cons b l ih =>
    rw [best]
    rcases List.mem_cons.mp h with rfl | h
    · split
      · exact ⟨_,rfl,Int.le_refl _⟩
      · split
        · exact ⟨_,rfl,Int.le_refl _⟩
        · exact ⟨_,rfl,by omega⟩
    · obtain ⟨c,hc,hl⟩ := ih h
      simp only [hc]
      split
      · exact ⟨_,rfl,by omega⟩
      · exact ⟨_,rfl,hl⟩

abbrev Ports (n : Nat) := List (Fin n × Int)
abbrev Inputs (n : Nat) := Fin n → Ports n

def Incoming (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (net : Inputs n) : Prop :=
  ∀ x y d, (y,d) ∈ net x ↔ G.adj y x ∧ d = w (y,x)

def receive (y : Fin n) (d : Int) (p : Packet n bits) : Label n :=
  ⟨p.hops.val+1,(p.weight.val : Int) + d,some y⟩

def readPort (incoming : Fin n → Option (Packet n bits)) (s : Fin n)
    (port : Fin n × Int) : Option (Label n) :=
  match incoming port.1 with
  | none => none
  | some p => if p.source = s then some (receive port.1 port.2 p) else none

def pool (ports : Ports n) (r : Row n) (incoming : Fin n → Option (Packet n bits))
    (s : Fin n) : List (Label n) :=
  (r s).toList ++ ports.filterMap (readPort incoming s)

def advance (ports : Ports n) (r : Row n) (incoming : Fin n → Option (Packet n bits)) : Row n :=
  fun s => best (pool ports r incoming s)

theorem advance_local (ports : Ports n) (r : Row n)
    {i j : Fin n → Option (Packet n bits)} (h : ∀ p ∈ ports, i p.1 = j p.1) :
    advance ports r i = advance ports r j := by
  funext s
  unfold advance pool
  have he : ports.filterMap (readPort i s) = ports.filterMap (readPort j s) := by
    apply List.filterMap_congr
    intro p hp
    simp only [readPort,h p hp]
  rw [he]

theorem pool_mem {ports : Ports n} {i : Fin n → Option (Packet n bits)} :
    a ∈ pool ports r i s ↔ r s = some a ∨
      ∃ y d, (y,d) ∈ ports ∧ ∃ p, i y = some p ∧ p.source = s ∧ a = receive y d p := by
  simp only [pool,List.mem_append,Option.mem_toList,List.mem_filterMap]
  apply or_congr_right
  constructor
  · rintro ⟨⟨y,d⟩,hm,he⟩
    change (match i y with
      | none => none
      | some p => if p.source = s then some (receive y d p) else none) = some a at he
    split at he
    · contradiction
    · rename_i p hp
      split at he
      · rename_i hs
        exact ⟨_,_,hm,p,hp,hs,(Option.some.inj he).symm⟩
      · contradiction
  · rintro ⟨y,d,hm,p,hp,hs,rfl⟩
    exact ⟨_,hm,by simp [readPort,hp,hs]⟩

def start (x : Fin n) (source : Bool) : Row n :=
  fun s => if source ∧ s = x then some ⟨0,0,none⟩ else none

def run (net : Inputs n) (bits : Nat) (S : Finset (Fin n)) : Nat → State n
  | 0 => fun x => start x (decide (x ∈ S))
  | k+1 =>
    let prev := run net bits S k
    let sent := fun y => emit bits k (prev y)
    fun x => advance (net x) (prev x) sent

end RestorableShortestPaths.Distributed
