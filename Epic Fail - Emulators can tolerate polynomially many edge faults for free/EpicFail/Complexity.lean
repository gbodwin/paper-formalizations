import EpicFail.Probe
namespace EpicFail.Search
open EpicFail.Odd EpicFail.Cover

variable {V : Type*} [DecidableEq V] {J : Edges V} {xs : List V}
  {x v : V} {t k n : ℕ} {L : List (Sym2 V)}

def singleC (J : Edges V) (xs : List V) (x v : V) (k : ℕ) (F : Edges V) (e : Sym2 V) :
    Meter (Option (List V × ℕ)) :=
  let b := bfsC (retry J F x v e) xs x v k
  (b.1.map (fun a => (a,2)),b.2)

def testC (J : Edges V) (xs : List V) (x v : V) (t k : ℕ) (L : List (Sym2 V)) :
    Meter (Option (List V × ℕ)) :=
  let F := L.toFinset
  let b := bfsC (J \ F) xs x v t
  match b.1 with
  | some a => (some (a,1),b.2)
  | none =>
    let r := firstHit (singleC J xs x v k F) L
    (r.1,b.2+r.2)

theorem test_spec (J : Edges V) (xs : List V) (x v : V) (t k : ℕ) (L : List (Sym2 V)) :
    (testC J xs x v t k L).1 = test J xs x v t k L ∧
    (testC J xs x v t k L).2 ≤ (L.length+1)*bfsCost xs.length := by
  obtain ⟨eq,le⟩ := bfs_spec (J \ L.toFinset) xs x v t
  simp only [testC,test,eq,Nat.succ_mul,add_comm _ (bfsCost _)]
  cases search (J \ L.toFinset) xs x v t with
  | some l => exact ⟨rfl,le.trans (Nat.le_add_right _ _)⟩
  | none =>
    have spec : ∀ e, (singleC J xs x v k L.toFinset e).1 =
        (search (retry J L.toFinset x v e) xs x v k).map (fun a => (a,2)) ∧
        (singleC J xs x v k L.toFinset e).2 ≤ bfsCost xs.length := by
      intro e
      obtain ⟨eq',le'⟩ := bfs_spec (retry J L.toFinset x v e) xs x v k
      exact ⟨by simp only [singleC,eq'],le'⟩
    obtain ⟨e,l⟩ := first_spec spec L
    exact ⟨e,Nat.add_le_add le l⟩

def solveC (J : Edges V) (xs : List V) (x v : V) (t k : ℕ) :
    ℕ → List (Sym2 V) → Meter (List (Sym2 V))
  | 0,L => (L,0)
  | fuel+1,L =>
    let b := testC J xs x v t k L
    match b.1 with
    | none => (L,b.2)
    | some (l,_) =>
      let r := solveC J xs x v t k fuel (L ++ edges x l).dedup
      (r.1,b.2+r.2)

theorem solve_spec (full : ∀ x, x ∈ xs) (ne : x ≠ v) (t k : ℕ)
    (sub : L.toFinset ⊆ J) (nd : L.Nodup) (fuel : ℕ) :
    (solveC J xs x v t k fuel L).1 = solve J xs x v t k fuel L ∧
    (solveC J xs x v t k fuel L).2 ≤ fuel*((J.card+1)*bfsCost xs.length) := by
  induction fuel generalizing L with
  | zero => simp [solveC,solve]
  | succ i ih =>
    obtain ⟨eq,le⟩ := test_spec J xs x v t k L
    have size := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at size
    have cap := le.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))
    simp only [solveC,solve,eq,Nat.succ_mul i,add_comm (i*_)]
    cases h : test J xs x v t k L with
    | none => exact ⟨rfl,cap.trans (Nat.le_add_right _ _)⟩
    | some a =>
      obtain ⟨l,d⟩ := a
      obtain ⟨p,_,_⟩ := witness full ne h
      have sub' : (L ++ edges x l).dedup.toFinset ⊆ J := by
        rw [List.toFinset_dedup,List.toFinset_append]
        exact Finset.union_subset sub p.sub
      obtain ⟨eq',le'⟩ := ih sub' (List.nodup_dedup _)
      exact ⟨eq',Nat.add_le_add cap le'⟩

end EpicFail.Search

namespace EpicFail.Search
variable {V : Type*} [LinearOrder V] {xs : List V}

def buildC (xs : List V) (k f : ℕ) : List (Sym2 V) → Meter (Edges V)
  | [] => (∅,0)
  | e::L =>
    let p := buildC xs k f L
    let b := solveC p.1 xs (ends e).1 (ends e).2 (2*k-1) k (p.1.card+1) []
    (if b.1.toFinset.card ≤ (2*k-1)*f then insert e p.1 else p.1,p.2+b.2)

def loopCost (n m : ℕ) := (m+1)*((m+1)*bfsCost n)

theorem build_spec (full : ∀ x, x ∈ xs) (k f : ℕ) (L : List (Sym2 V))
    (simple : ∀ x, s(x,x) ∉ L) :
    (buildC xs k f L).1 = build xs k f L ∧
    (buildC xs k f L).2 ≤ L.length*loopCost xs.length L.length := by
  induction L with
  | nil => simp [buildC,build]
  | cons e L ih =>
    obtain ⟨eq,le⟩ := ih (fun x h => simple x (List.mem_cons_of_mem _ h))
    let J := build xs k f L
    have size : J.card ≤ L.length := by
      unfold J
      rw [build_eq]
      exact (Finset.card_le_card (run_sub _ _)).trans (List.toFinset_card_le _)
    have ne : (ends e).1 ≠ (ends e).2 := by
      intro h
      apply simple (ends e).2
      have he := endpoints_ok e
      rw [h] at he
      exact List.mem_cons.mpr (.inl he)
    obtain ⟨eq',le'⟩ := solve_spec (J := J) (L := []) full ne (2*k-1) k
      (by simp) (by simp) (J.card+1)
    have mono : ∀ i, i ≤ L.length+1 → loopCost xs.length i ≤ loopCost xs.length (L.length+1) :=
      fun i hi => Nat.mul_le_mul (Nat.succ_le_succ hi)
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi))
    simp only [buildC,build,eq,List.length_cons,Nat.succ_mul L.length]
    constructor
    · unfold J at eq'
      rw [eq']
      rfl
    · exact Nat.add_le_add (le.trans (Nat.mul_le_mul_left _ (mono _ (Nat.le_succ _))))
        (le'.trans (mono _ (size.trans (Nat.le_succ _))))

end EpicFail.Search
