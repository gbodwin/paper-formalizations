import EpicFail.ListSearch
namespace EpicFail.Work
open Search EpicFail.Odd
variable {V α : Type*} {m n : ℕ}

/-- Keep the last occurrence of each edge, matching List.dedup.
Scanning the unprocessed suffix avoids an uncharged set insertion. -/
def distinct [DecidableEq α] : List α → Meter (List α)
  | [] => ([],1)
  | a::L =>
    let z := distinct L
    let s := contains a L
    (if s.1 then z.1 else a::z.1,z.2+(s.2+1))

theorem distinct_spec [DecidableEq α] (L : List α) (h : L.length ≤ m) :
    (distinct L).1 = L.dedup ∧ (distinct L).2 ≤ 1+L.length*(m+2) := by
  induction L with
  | nil => simp [distinct]
  | cons a L ih =>
    rw [List.length_cons] at h
    obtain ⟨eq,le⟩ := ih (by omega)
    obtain ⟨eq',le'⟩ := contains_spec a L
    simp only [distinct,eq,eq',decide_eq_true_eq,List.dedup_cons,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

variable [DecidableEq V] {A L : List (Sym2 V)} {xs : List V} {x v : V}

def retryList (A L : List (Sym2 V)) (xs : List V) (x v : V) (k : ℕ) (e : Sym2 V) :=
  let r := bfs (available A L (some e) s(x,v)) xs x v k
  (r.1.map (fun l => (l,2)),r.2+1)

def check (A : List (Sym2 V)) (xs : List V) (x v : V) (t k : ℕ) (L : List (Sym2 V)) :
    Meter (Option (List V × ℕ)) :=
  let r := bfs (available A L none s(x,v)) xs x v t
  match r.1 with
  | some l => (some (l,1),r.2+2)
  | none =>
    let s := firstHit (retryList A L xs x v k) L
    (s.1,r.2+2+s.2)

def checkCost (n m : ℕ) := bfsCost n m+2+m*(bfsCost n m+1)

theorem check_spec (ha : A.length ≤ m) (hl : L.length ≤ m)
    (xs : List V) (x v : V) (t k : ℕ) :
    (check A xs x v t k L).1 = test A.toFinset xs x v t k L ∧
    (check A xs x v t k L).2 ≤ checkCost xs.length m := by
  obtain ⟨eq,le⟩ := bfs_spec (available_spec ha hl x v none) xs x v t
  simp only [check,test,eq,checkCost]
  cases search (A.toFinset \ L.toFinset) xs x v t with
  | some l => exact ⟨rfl,by dsimp; omega⟩
  | none =>
    have spec : ∀ e, (retryList A L xs x v k e).1 =
        (search (retry A.toFinset L.toFinset x v e) xs x v k).map (fun l => (l,2)) ∧
        (retryList A L xs x v k e).2 ≤ bfsCost xs.length m+1 := by
      intro e
      obtain ⟨eq',le'⟩ := bfs_spec (available_spec ha hl x v (some e)) xs x v k
      exact ⟨by simp only [retryList,eq'], Nat.succ_le_succ le'⟩
    obtain ⟨a,b⟩ := first_spec spec L
    exact ⟨a,Nat.add_le_add (Nat.add_le_add_right le 2) (b.trans (Nat.mul_le_mul_right _ hl))⟩

/-- In addition to the recursive calls, charge traversal of the returned
path to form edges, copying the left list during append, and lengths. -/
def loop (A : List (Sym2 V)) (xs : List V) (x v : V) (t k : ℕ) :
    ℕ → List (Sym2 V) → Meter (List (Sym2 V))
  | 0,L => (L,1)
  | fuel+1,L =>
    let r := check A xs x v t k L
    match r.1 with
    | none => (L,r.2+1)
    | some (l,_) =>
      let b := distinct (L ++ edges x l)
      let next := loop A xs x v t k fuel b.1
      (next.1,next.2+(r.2+2*(L.length+l.length)+b.2+5))

def iteration (n m : ℕ) :=
  checkCost n m+2*(m+m)+(1+(m+m)*(m+m+2))+5

theorem loop_spec (ha : A.length ≤ m) (full : ∀ x, x ∈ xs) (ne : x ≠ v)
    (t k : ℕ) (sub : L.toFinset ⊆ A.toFinset) (nd : L.Nodup) (fuel : ℕ) :
    let r := loop A xs x v t k fuel L
    r.1 = solve A.toFinset xs x v t k fuel L ∧ r.1.Nodup ∧
    r.2 ≤ 1+fuel*iteration xs.length m := by
  induction fuel generalizing L with
  | zero => simp [loop,solve,nd]
  | succ i ih =>
    have small := (List.toFinset_card_le (l := A)).trans ha
    have len := (Finset.card_le_card sub).trans small
    rw [List.toFinset_card_of_nodup nd] at len
    obtain ⟨eq,le⟩ := check_spec ha len xs x v t k
    simp only [loop,solve,eq,Nat.succ_mul i]
    cases h : test A.toFinset xs x v t k L with
    | none =>
      refine ⟨rfl,nd,?_⟩
      dsimp
      have step : checkCost xs.length m ≤ iteration xs.length m := by unfold iteration; omega
      omega
    | some a =>
      obtain ⟨l,d⟩ := a
      obtain ⟨p,_,_⟩ := witness full ne h
      have short := (Finset.card_le_card p.sub).trans small
      rw [p.size] at short
      have size : (L ++ edges x l).length ≤ m+m := by simp only [List.length_append,edges_length]; omega
      obtain ⟨ef,lf⟩ := distinct_spec _ size
      have sub' : (L ++ edges x l).dedup.toFinset ⊆ A.toFinset := by
        rw [List.toFinset_dedup,List.toFinset_append]
        exact Finset.union_subset sub p.sub
      obtain ⟨sol,simple,cost⟩ := ih sub' (List.nodup_dedup _)
      have upper := lf.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) 1)
      simp only [ef]
      refine ⟨sol,simple,?_⟩
      rw [← Nat.add_assoc 1]
      apply Nat.add_le_add cost
      unfold iteration
      omega

def cut (A : List (Sym2 V)) (xs : List V) (x v : V) (t k : ℕ) :=
  let z := loop A xs x v t k (A.length+1) []
  (z.1,z.2+A.length+2)

def cutCost (n m : ℕ) := 1+(m+1)*iteration n m+m+2

theorem cut_spec (ha : A.length ≤ m) (nd : A.Nodup) (full : ∀ x, x ∈ xs) (ne : x ≠ v)
    (t k : ℕ) :
    let z := cut A xs x v t k
    z.1.toFinset = approx A.toFinset xs x v t k ∧ z.1.Nodup ∧ z.2 ≤ cutCost xs.length m := by
  obtain ⟨eq,no,le⟩ := loop_spec ha full ne t k (L := []) (by simp) (by simp) (A.length+1)
  have up := le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show A.length+1 ≤ m+1 by omega)) 1)
  refine ⟨?_,no,?_⟩
  · simp only [cut,eq,approx,List.toFinset_card_of_nodup nd]
  · simp only [cut,cutCost]; omega

theorem approximation (nd : A.Nodup) (full : ∀ x, x ∈ xs) (ne : x ≠ v) {t k : ℕ}
    (le : k ≤ t) :
    let z := cut A xs x v t k
    z.2 ≤ cutCost xs.length A.length ∧ z.1.toFinset ⊆ A.toFinset ∧
    Cover.Feasible (Request A.toFinset x v t k) z.1.toFinset ∧
    ∀ O, Cover.Feasible (Request A.toFinset x v t k) O → z.1.length ≤ t*O.card := by
  obtain ⟨eq,no,cost⟩ := cut_spec le_rfl nd full ne t k
  obtain ⟨sub,feas,i,_,_,opt⟩ := theorem_seven_two A.toFinset full ne le
  simp only
  rw [← List.toFinset_card_of_nodup no,eq]
  exact ⟨cost,sub,feas,fun O h => (opt O h).2⟩

end EpicFail.Work
