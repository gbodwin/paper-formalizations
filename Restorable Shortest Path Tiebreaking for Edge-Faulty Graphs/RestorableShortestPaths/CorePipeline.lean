import RestorableShortestPaths.CoreDeadlines

/-!
# Correctness of pipelined weighted BFS

A stored label always describes an actual walk. Once a canonical parent
has broadcast, the receiver retains its exact optimal label in all future
slots. Because parents broadcast earlier than children, the local deadline
test is exact, closing the induction without assuming a global source list.
-/

namespace RestorableShortestPaths.Distributed

variable {n bits k D : Nat} {G : Graph (Fin n)} {w : Arc (Fin n) → Int}
    {π : Scheme (Fin n)} {S : Finset (Fin n)} {s t x y : Fin n}
    {a b : Label n} {net : Inputs n} {R : State n} {L : List (Label n)}

def Actual (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (S : Finset (Fin n))
    (x s : Fin n) (a : Label n) : Prop :=
  s ∈ S ∧ ∃ p, Walk G s x p ∧ a = label w p

def Arrived (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (π : Scheme (Fin n))
    (S : Finset (Fin n)) (x s : Fin n) (k : Nat) : Prop :=
  s = x ∨ ∃ y, Link G π s y x ∧ deadline G w π S y s < k

structure ValidState (G : Graph (Fin n)) (w : Arc (Fin n) → Int) (π : Scheme (Fin n))
    (S : Finset (Fin n)) (k : Nat) (R : State n) : Prop where
  actual : ∀ {x s a}, R x s = some a → Actual G w S x s a
  arrived : ∀ {x s}, s ∈ S → Arrived G w π S x s k → R x s = some (label w (π s x))

theorem ValidState.current (h : ValidState G w π S k R) (hg : Generated G w π) (x : Fin n) :
    Current (R x) (reference G w π S x) k := by
  constructor
  · intro s b hb
    obtain ⟨hs,p,hp,rfl⟩ := h.actual hb
    exact ⟨_,reference_hit hs hp.reach w π,(hg.hit hp.reach).shortest.min _ hp⟩
  · intro s a ha hk
    obtain ⟨hs,hr,rfl⟩ := reference_iff.mp ha
    apply h.arrived hs
    rcases link_or_root hg hr with he | ⟨y,hy⟩
    · exact Or.inl he
    · exact Or.inr ⟨y,hy,(hy.earlier hg hs).trans_le hk⟩

theorem ValidState.emit_iff (h : ValidState G w π S k R) (hg : Generated G w π)
    {p : Packet n bits} :
    emit bits k (R y) = some p ↔ ∃ s, s ∈ S ∧ Reach G s y ∧
      deadline G w π S y s = k ∧ p = packet bits s (label w (π s y)) := by
  rw [(h.current hg y).emit_iff]
  constructor
  · rintro ⟨s,a,ha,hk,hp⟩
    obtain ⟨hs,hr,rfl⟩ := reference_iff.mp ha
    exact ⟨_,hs,hr,hk,hp⟩
  · rintro ⟨s,hs,hr,hk,hp⟩
    exact ⟨_,_,reference_hit hs hr w π,hk,hp⟩

theorem best_exact (hg : Generated G w π)
    (hall : ∀ a ∈ L, Actual G w S x s a) (he : label w (π s x) ∈ L) :
    best L = some (label w (π s x)) := by
  obtain ⟨b,hb,hle⟩ := best_le he
  obtain ⟨_,p,hp,rfl⟩ := hall _ (best_mem hb)
  rwa [(hg.hit hp.reach).unique p hp hle] at hb

theorem valid_start (hg : Generated G w π) (S : Finset (Fin n)) :
    ValidState G w π S 0 (fun x => start x (decide (x ∈ S))) := by
  constructor
  · intro x s a ha
    simp only [start,decide_eq_true_eq] at ha
    split at ha
    · rename_i hh
      obtain ⟨hs,rfl⟩ := hh
      exact ⟨hs,[],.nil _,(Option.some.inj ha).symm⟩
    · contradiction
  · intro x s hs h
    rcases h with rfl | ⟨_,_,hl⟩
    · simp [start,hs,hg.scheme.self,label]
    · omega

def messages (bits k : Nat) (R : State n) : Fin n → Option (Packet n bits) :=
  fun y => emit bits k (R y)

theorem ValidState.pool_actual (hi : ValidState G w π S k R)
    (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (ha : a ∈ pool (net x) (R x) (messages bits k R) s) : Actual G w S x s a := by
  rcases pool_mem.mp ha with hold | ⟨y,d,hy,p,hp,hs,rfl⟩
  · exact hi.actual hold
  · obtain ⟨he,rfl⟩ := (hn _ _ _).mp hy
    obtain ⟨z,hz,hr,_,rfl⟩ := (hi.emit_iff hg).mp hp
    change z = s at hs
    subst z
    exact ⟨hz,_,(hg.hit hr).shortest.walk.append (.single he),receive_eq hg hf hr x⟩

theorem ValidState.pool_exact (hi : ValidState G w π S k R)
    (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (hs : s ∈ S) (ha : Arrived G w π S x s (k+1)) :
    label w (π s x) ∈ pool (net x) (R x) (messages bits k R) s := by
  rw [pool_mem]
  rcases ha with he | ⟨y,hy,hl⟩
  · exact Or.inl (hi.arrived hs (Or.inl he))
  · by_cases hh : deadline G w π S y s < k
    · exact Or.inl (hi.arrived hs (Or.inr ⟨_,hy,hh⟩))
    have hd : deadline G w π S y s = k := by omega
    have hp : emit bits k (R y) = some (packet bits s (label w (π s y))) :=
      (hi.emit_iff hg).mpr ⟨_,hs,hy.reach,hd,rfl⟩
    refine Or.inr ⟨y,w (y,x),(hn _ _ _).mpr ⟨hy.edge,rfl⟩,_,hp,rfl,?_⟩
    rw [receive_eq hg hf hy.reach,hy.path]

theorem valid_run (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (S : Finset (Fin n)) (k : Nat) :
    ValidState G w π S k (run net bits S k) := by
  induction k with
  | zero => exact valid_start hg S
  | succ k ih =>
    constructor
    · intro x s a ha
      exact ih.pool_actual hg hn hf (best_mem ha)
    · intro x s hs h
      exact best_exact hg (fun _ hm => ih.pool_actual hg hn hf hm) (ih.pool_exact hg hn hf hs h)

theorem run_exact (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (hD : Diameter G D) (S : Finset (Fin n)) (hk : D + S.card - 1 ≤ k) :
    run net bits S k = reference G w π S := by
  have hi := valid_run hg hn hf S k
  funext x s
  by_cases hh : s ∈ S ∧ Reach G s x
  · have hl := (deadline_bound hg hD hh.1 hh.2).trans hk
    have he := reference_hit hh.1 hh.2 w π
    exact ((hi.current hg x).ready he hl).trans he.symm
  · have he : reference G w π S x s = none := by
      classical
      simp [reference,hh]
    rw [he]
    cases ha : run net bits S k x s with
    | none => rfl
    | some a =>
      obtain ⟨hs,p,hp,_⟩ := hi.actual ha
      exact (hh ⟨hs,hp.reach⟩).elim

/-- The reported row is permanent. At most one broadcast for a fixed
source is ever sent by a vertex, even when no diameter bound is known. -/
theorem emit_once (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    {i j : Nat} {p q : Packet n bits}
    (hp : emit bits i (run net bits S i x) = some p)
    (hq : emit bits j (run net bits S j x) = some q) (hs : p.source = q.source) : i = j := by
  obtain ⟨u,_,_,hu,rfl⟩ := ((valid_run hg hn hf S i).emit_iff hg).mp hp
  obtain ⟨v,_,_,hv,rfl⟩ := ((valid_run hg hn hf S j).emit_iff hg).mp hq
  change u = v at hs
  subst v
  exact hu.symm.trans hv

theorem quiescent (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (hD : Diameter G D) (S : Finset (Fin n)) (hk : D + S.card ≤ k) (x : Fin n) :
    emit bits k (run net bits S k x) = none := by
  cases he : emit bits k (run net bits S k x) with
  | none => rfl
  | some p =>
    obtain ⟨s,hs,hr,hk',_⟩ := ((valid_run hg hn hf S k).emit_iff hg).mp he
    have h₁ := deadline_bound hg hD hs hr
    have h₂ : 0 < S.card := Finset.card_pos.mpr ⟨_,hs⟩
    omega

end RestorableShortestPaths.Distributed
