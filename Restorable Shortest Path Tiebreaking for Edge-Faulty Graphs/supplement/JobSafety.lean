import Prepare
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}

variable {raw raw' lo lo' : Mail n} {L B : Nat}

theorem heard (h : net x = net' x) (hn : FitsPorts net N x) (r : near N x raw raw') :
    listen net raw x = listen net' raw' x := by
  funext y
  simp only [listen,←h]
  split
  · next hy =>
      rcases hy with rfl | hy
      · exact r.1
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact r.2 p.1 (hn p hp)
  · rfl

theorem jobs_safe {m d cap j : Nat} {u v : Fin n → Shift m q}
    (limit : WireLimit n c bits q) (hm : m ≤ n^5)
    (h : net x = net' x) (hn : FitsPorts net N x)
    (K : Fin m → Key (Fin n)) (s : Fin m → Fin n)
    {R R' : Fin m → Fin n → Data n} (hr : ∀ i, R i x = R' i x) (ha : u x = v x) :
    let J := fun i => localSearch (K i) (R i) net (s i) bits L B
    let J' := fun i => localSearch (K i) (R' i) net' (s i) bits L B
    Safe N x (fun y _ => DeliveryBudget.search J d cap u j y)
      (fun y _ => DeliveryBudget.search J' d cap v j y)
      (∀ i, RawQueue.run J d cap u j i x = RawQueue.run J' d cap v j i x) := by
  dsimp only
  refine search_safe limit hm ?_ ?_ ?_ ?_ ha d cap j
  · intro i p hp
    exact hn p (List.mem_of_mem_filter hp)
  · intro i; simp only [localSearch,seed,survive,h,hr]
  · intro i; simp only [localSearch,survive,h]
  · intro i; simp only [localSearch,hr,and_self]

theorem single_safe {u v : Fin n → Shift (addresses₁ n) q}
    (limit : WireLimit n c bits q) (hn : 2 ≤ n)
    (h : net x = net' x) (hp : FitsPorts net N x) (r : near N x raw raw')
    (ha : u x = v x) (σ L B d cap j : Nat) :
    let J := readSingles net bits σ L B raw
    let J' := readSingles net' bits σ L B raw'
    Safe N x (fun y _ => DeliveryBudget.search J d cap u j y)
      (fun y _ => DeliveryBudget.search J' d cap v j y)
      (∀ i, RawQueue.run J d cap u j i x = RawQueue.run J' d cap v j i x) := by
  have eq := heard h hp r
  exact jobs_safe (L:=L) (B:=B) (d:=d) (cap:=cap) (j:=j) limit (ids₁_bound hn) h hp
    (fun i => one ((id₁ n).symm i).2) (fun i => ((id₁ n).symm i).1)
    (R:=fun i => baseView net bits σ (stored L B) raw ((id₁ n).symm i).1)
    (R':=fun i => baseView net' bits σ (stored L B) raw' ((id₁ n).symm i).1)
    (fun i => by simp only [baseView,eq]) ha

theorem double_safe {u v : Fin n → Shift (addresses₂ n) q}
    (limit : WireLimit n c bits q)
    (h : net x = net' x) (hp : FitsPorts net N x) (r : near N x raw raw')
    (l : near N x lo lo') (ha : u x = v x) (σ L B d cap j : Nat) :
    let J := readDoubles net bits σ L B raw lo
    let J' := readDoubles net' bits σ L B raw' lo'
    Safe N x (fun y _ => DeliveryBudget.search J d cap u j y)
      (fun y _ => DeliveryBudget.search J' d cap v j y)
      (∀ i, RawQueue.run J d cap u j i x = RawQueue.run J' d cap v j i x) := by
  have eq := heard h hp r
  have eq' := heard h hp l
  exact jobs_safe (L:=L) (B:=B) (d:=d) (cap:=cap) (j:=j) limit (ids₂_bound n) h hp
    (fun i => two ((id₂ n).symm i).2.1 ((id₂ n).symm i).2.2) (fun i => ((id₂ n).symm i).1)
    (R:=fun i => lowerView net bits σ (stored L B) B raw lo ((id₂ n).symm i).1)
    (R':=fun i => lowerView net' bits σ (stored L B) B raw' lo' ((id₂ n).symm i).1)
    (fun i => by simp only [lowerView,eq,eq']) ha

theorem vote₁ {U V : Memory n (addresses₁ n)}
    (h : net x = net' x) (hp : FitsPorts net N x) (r : near N x raw raw')
    (ha : A x=A' x) (hu : ∀ i, U i x = V i x) (bits σ L : Nat) :
    voted₁ A U net bits σ L raw x = voted₁ A' V net' bits σ L raw' x := by
  funext y
  simp only [voted₁,publish,row,baseView,heard h hp r,ha,hu]
  rfl

theorem vote₂ {U V : Memory n (addresses₂ n)}
    (h : net x = net' x) (hp : FitsPorts net N x) (r : near N x raw raw') (l : near N x lo lo')
    (ha : A x=A' x) (hu : ∀ i, U i x = V i x) (bits σ L : Nat) :
    voted₂ A U net bits σ L raw lo x = voted₂ A' V net' bits σ L raw' lo' x := by
  funext y
  simp only [voted₂,publish,row,lowerView,heard h hp r,heard h hp l,ha,hu]
  rfl
#print axioms single_safe
#print axioms double_safe
end CheckTemporal
