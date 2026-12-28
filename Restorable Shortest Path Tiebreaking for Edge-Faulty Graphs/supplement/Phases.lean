import Chain
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}

theorem intro_safe {u v : Tape n (c+5)} (h : P x = P' x) (e : u x = v x) :
    Safe (P x) x (introSlot u) (introSlot v) (setup P u x = setup P' v x) := by
  apply fixed_out
  · intro y; simp [introSlot,e]
  · intro hr; simp only [setup,←h,e]
    apply setup_local
    intro y hy
    simpa [introSlot] using hr y hy

def FitsPorts (net : Inputs n) (N : List (Fin n)) (x : Fin n) :=
  ∀ p ∈ net x, p.1 ∈ N

theorem setup_fits (P : Neighbors n) (u : Tape n c) (x : Fin n) :
    FitsPorts (setup P u) (P x) x := by
  intro p hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  exact hy

def bfs (net : Inputs n) (c : Nat) (S : Finset (Fin n)) (t : Nat) : Lines n :=
  fun u _ => [broadcast (distanceSize n (c+5)) t (live net (distanceSize n (c+5)) S t u)]

theorem bfs_eq (net : Inputs n) (c : Nat) (S : Finset (Fin n)) (j : Nat) :
    (fun u _ : Fin n => baseSlots net c j S u) = rounds (bfs net c S) j := by
  induction j with
  | zero => funext u v; simp [rounds,baseSlots]
  | succ j ih =>
    rw [rounds,←ih]; funext u v
    simp [cat,baseSlots,List.range_succ,bfs]

theorem bfs_safe (h : net x = net' x) (hn : FitsPorts net N x)
    (hs : x ∈ S ↔ x ∈ S') (c j : Nat) :
    Safe N x (fun u _ => baseSlots net c j S u) (fun u _ => baseSlots net' c j S' u)
      (live net (distanceSize n (c+5)) S j x = live net' (distanceSize n (c+5)) S' j x) := by
  rw [bfs_eq,bfs_eq]
  have state (t) (prior : Prior N x (bfs net c S) (bfs net' c S') t) :
      live net (distanceSize n (c+5)) S t x = live net' (distanceSize n (c+5)) S' t x := by
    induction t with
    | zero => simp [live,hs]
    | succ t ih =>
      have eq := ih (fun r hr => prior r (by omega))
      simp only [live,eq,←h]
      apply process_local
      intro p hp
      simpa only [bfs,List.cons.injEq,true_and,and_true] using prior t (by omega) p.1 (hn p hp)
  refine (rounds_safe (k:=1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ j).weaken (state j)
  intro t prior y
  simp only [bfs,state t prior]

theorem search_safe {J J' : Jobs n bits m} {u v : Fin n → Shift m q}
    (limit : WireLimit n c bits q) (hm : m ≤ n^5)
    (hp : ∀ i, FitsPorts (J i).net N x)
    (hseed : ∀ i, (J i).seed x = (J' i).seed x)
    (hport : ∀ i, (J i).net x = (J' i).net x)
    (hjob : ∀ i, (J i).source = (J' i).source ∧ (J i).offset x = (J' i).offset x)
    (ha : u x = v x) (d cap j : Nat) :
    Safe N x (fun y _ => DeliveryBudget.search J d cap u j y) (fun y _ => DeliveryBudget.search J' d cap v j y)
      (∀ i, RawQueue.run J d cap u j i x = RawQueue.run J' d cap v j i x) := by
  unfold DeliveryBudget.search
  rw [slots_rounds,slots_rounds]
  have step (t) (prior : Prior N x (fun k y _ => CheckTrace.history J d cap u k y)
      (fun k y _ => CheckTrace.history J' d cap v k y) t) :=
    CheckTrace.causal (d:=d) (cap:=cap) limit hm hseed hport hjob ha t
      (fun k hk i p h => prior k hk p.1 (hp i p h))
  exact (rounds_safe (F:=fun k y _ => CheckTrace.history J d cap u k y)
    (G:=fun k y _ => CheckTrace.history J' d cap v k y) (k:=cap)
    (fun _ _ _ => pad_length ..) (fun _ _ _ => pad_length ..)
    (fun t prior _ => (step t prior).2) j).weaken (fun r => (step j r).1)

#print axioms bfs_safe
#print axioms search_safe
end CheckTemporal
