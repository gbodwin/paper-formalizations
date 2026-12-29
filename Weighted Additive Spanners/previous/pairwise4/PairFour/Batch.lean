import PairFour.Law
open Finset
namespace WA.Exec.Demand
open Four (remaining remain_iff remain_eq)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {H : Ed V} {rs : List (Proposal V)}
local notation "n" => Fintype.card V

structure Accepted (V : Type) where
  graph : Ed V
  used : ℕ
  selected : List (Proposal V)

def next (N : Network V) (P : Finset (V × V)) (q : ℕ) (H : Ed V) (R : Proposal V) :=
  let A := trial N P q R
  if #A ≤ 98*(6*n*q^2) then H ∪ A else H

/-- Stop at the first accepted trial whose union leaves few enough demands. -/
def batch (N : Network V) (P : Finset (V × V)) (q : ℕ) :
    Ed V → List (Proposal V) → Option (Accepted V)
  | _, [] => none
  | H, R::rs =>
    let B := next N P q H R
    if #(trial N P q R) ≤ 98*(6*n*q^2) ∧ 128*#(remaining N P B) ≤ #P then
      some ⟨B,1,[R]⟩
    else (batch N P q B rs).map (fun o => ⟨o.graph,o.used+1,
      if #(trial N P q R) ≤ 98*(6*n*q^2) then R::o.selected else o.selected⟩)

def pool (N : Network V) (P : Finset (V × V)) (q : ℕ) (H : Ed V)
    (rs : List (Proposal V)) := rs.foldl (next N P q) H

theorem next_spec (hp : #P ≤ q^7) (sub : H ⊆ N.E) (R : Proposal V) :
    next N P q H R ⊆ N.E ∧ #(next N P q H R) ≤ #H + 98*(6*n*q^2) := by
  unfold next
  dsimp only
  split
  · exact ⟨union_subset sub (trial_sub N hp R),(card_union_le ..).trans (Nat.add_le_add le_rfl ‹_›)⟩
  exact ⟨sub,Nat.le_add_right ..⟩

theorem batch_spec {o : Accepted V} (hp : #P ≤ q^7) (sub : H ⊆ N.E)
    (e : batch N P q H rs = some o) :
    o.graph ⊆ N.E ∧ #o.graph ≤ #H + o.used*(98*(6*n*q^2)) ∧
    128*#(remaining N P o.graph) ≤ #P ∧ 0 < o.used ∧ o.used ≤ rs.length ∧
    o.graph = pool N P q H (rs.take o.used) := by
  induction rs generalizing H o with
  | nil => simp [batch] at e
  | cons R rs ih =>
    obtain ⟨incl,le⟩ := next_spec hp sub R
    rw [batch] at e
    split at e
    · rename_i h
      cases e
      exact ⟨incl,by simpa using le,h.2,by simp,by simp,by simp [pool]⟩
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp e
    subst o
    obtain ⟨sub',sz,small,_,num,eq⟩ := ih incl ha
    refine ⟨sub',?_,small,Nat.succ_pos _,Nat.succ_le_succ num,?_⟩
    · dsimp only
      rw [Nat.succ_mul]
      omega
    simpa only [pool,List.take_succ_cons,List.foldl_cons] using eq

theorem fail_large (e : batch N P q H rs = none)
    (bad : #P < 128*#(remaining N P H) ∨ ∃ R ∈ rs, #(trial N P q R) ≤ 98*(6*n*q^2)) :
    #P < 128*#(remaining N P (pool N P q H rs)) := by
  induction rs generalizing H with
  | nil => simpa [pool] using bad
  | cons R rs ih =>
    rw [batch] at e
    split at e
    · contradiction
    rename_i no
    refine ih (Option.map_eq_none_iff.mp e) ?_
    by_cases le : #(trial N P q R) ≤ 98*(6*n*q^2)
    · exact .inl (Nat.lt_of_not_ge (fun h => no ⟨le,h⟩))
    rw [show next N P q H R = H from ite_eq_right le]
    rcases bad with h|⟨x,hx,t⟩
    · exact .inl h
    rcases List.mem_cons.mp hx with rfl|mem
    · exact (le t).elim
    exact .inr ⟨x,mem,t⟩

theorem pool_eq (N : Network V) (P : Finset (V × V)) (q k : ℕ)
    (z : Draw (Proposal V) k) (H : Ed V) :
    pool N P q H (Two.tape _ k z) = H ∪ WA.run (trial N P q) (6*n*q^2) k z := by
  induction k generalizing H with
  | zero => simp [pool,Two.tape,WA.run]
  | succ k ih =>
    obtain ⟨R,z⟩ := z
    rw [Two.tape,WA.run]
    change pool N P q (next N P q H R) (Two.tape _ k z) = _
    rw [ih]
    by_cases h : #(trial N P q R) ≤ 98*(6*n*q^2) <;>
      ext <;> simp [next,cap,h]

end WA.Exec.Demand
