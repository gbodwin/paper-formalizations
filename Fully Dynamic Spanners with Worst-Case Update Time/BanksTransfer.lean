import BanksRows
import DynamicSpanners.Buffered.Rotation

namespace DynamicSpanners.Regroup.Link.Cycle
open Buffered Finset
variable {n : ℕ}
abbrev Arc (n : ℕ) := Edge (Fin n)
abbrev G (n : ℕ) := Graph (Fin n)

def migrant (g : G n) := (ordered g).head?

theorem migrant_none {g : G n} (h : migrant g = none) : g = ∅ := by
  have a := List.head?_eq_none_iff.mp h
  rw [← (ordered_ok g).2.1,a,List.toFinset_nil]

theorem migrant_mem {g : G n} {e : Arc n} (h : migrant g = some e) : e ∈ g := by
  rw [← (ordered_ok g).2.1]
  exact List.mem_toFinset.mpr (List.mem_of_mem_head? h)

/-- Process the external edit, then move the first surviving old arc, if any. -/
def direct (r l : Log (Fin n)) (e : Arc n) :=
  if e ∈ r.now then
    let t := Buffered.push r e
    match migrant t.now with
    | none => (t,l)
    | some f => (Buffered.push t f,Buffered.push l f)
  else match migrant r.now with
    | none => (r,Buffered.push l e)
    | some f => (Buffered.push r f,Buffered.push (Buffered.push l e) f)

theorem direct_ok (r l : Log (Fin n)) (e : Arc n) (h : Disjoint r.now l.now) :
    let q := direct r l e
    Disjoint q.1.now q.2.now ∧ q.1.now ∪ q.2.now = toggle (r.now ∪ l.now) e ∧
    q.1.now.card ≤ r.now.card-1 ∧ q.1.len ≤ r.len+2 ∧ q.2.len ≤ l.len+2 := by
  have no := disjoint_left.mp h
  unfold direct
  split
  next yes =>
    have sub : (Buffered.push r e).now = r.now.erase e := by rw [push_now,toggle,ite_eq_left yes]
    have eq : (Buffered.push r e).now ∪ l.now = toggle (r.now ∪ l.now) e := by
      rw [sub,toggle,ite_eq_left (mem_union_left _ yes)]
      ext f
      have := no yes
      simp only [mem_union,mem_erase]; grind
    have cut : (Buffered.push r e).now.card = r.now.card-1 := by rw [sub,card_erase_of_mem yes]
    have ds : Disjoint (Buffered.push r e).now l.now := by rw [sub]; exact h.mono_left (erase_subset ..)
    dsimp only
    cases he : migrant (Buffered.push r e).now with
    | none => exact ⟨ds,eq,cut.le,Nat.le_succ _,by dsimp; omega⟩
    | some f =>
      have inside := migrant_mem he
      have other := disjoint_left.mp ds inside
      rw [← eq]
      simp only [push_now (Buffered.push r e) f,push_now l f]
      rw [toggle,ite_eq_left inside,toggle,ite_eq_right other,card_erase_of_mem inside]
      refine ⟨disjoint_left.mpr ?_,?_,by omega,le_rfl,Nat.le_succ _⟩
      · intro x hx hx'
        have := disjoint_left.mp ds (mem_erase.mp hx).2
        simp only [mem_erase,mem_insert] at hx hx'
        grind
      · ext x; simp only [mem_union,mem_erase,mem_insert]; grind
  next ne =>
    split
    next empty =>
      have z := migrant_none empty
      simp only [push_now,z,empty_union,disjoint_empty_left,card_empty]
      exact ⟨trivial,trivial,le_rfl,by omega,Nat.le_succ _⟩
    next f a =>
      have inside := migrant_mem a
      have other : f ∉ toggle l.now e := by
        have := no inside
        unfold toggle; split <;> simp only [mem_insert,mem_erase] <;> grind
      have moved : toggle (toggle l.now e) f = insert f (toggle l.now e) := by
        rw [toggle,ite_eq_right other]
      have del : toggle r.now f = r.now.erase f := by rw [toggle,ite_eq_left inside]
      simp only [push_now,moved,del,card_erase_of_mem inside]
      refine ⟨disjoint_left.mpr ?_,?_,le_rfl,Nat.le_succ _,le_rfl⟩
      · intro x hx hxl
        have := no (mem_erase.mp hx).2
        simp only [mem_insert,toggle] at hxl
        split_ifs at hxl <;> simp only [mem_erase,mem_insert] at hxl hx <;> grind
      · ext x
        simp only [toggle,mem_union,ne,false_or]
        split_ifs <;> simp only [mem_erase,mem_insert,mem_union] <;> grind

def step (v : Fin n) (s : Pair (Fin n)) (e : Arc n) : Pair (Fin n) :=
  let q := direct s.old s.new e
  if s.age+1 = n^2 then ⟨q.2,emptyLog v,0⟩ else ⟨q.1,q.2,s.age+1⟩

theorem step_ok (v : Fin n) (s : Pair (Fin n)) (e : Arc n) (h : Buffered.Safe (n^2) s) :
    (step v s e).graph = toggle s.graph e ∧ Buffered.Safe (n^2) (step v s e) := by
  obtain ⟨a,b,d,f,j⟩ := h
  obtain ⟨dis,eq,drop,left,right⟩ := direct_ok _ _ e a
  have cap : (toggle s.graph e).card ≤ n^2 := by
    simpa [Nat.pow_two] using card_le_univ (toggle s.graph e)
  change _ = toggle s.graph e at eq
  unfold step
  split
  next boundary =>
    have z : (direct s.old s.new e).1.now = ∅ := card_eq_zero.mp (by omega)
    rw [z,empty_union] at eq
    have empty : (emptyLog v).now = ∅ := rfl
    have len : (emptyLog v).len = 0 := rfl
    simp only [Pair.graph,Buffered.Safe,empty,union_empty,disjoint_empty_right,len,Nat.add_zero,
      Nat.mul_zero,eq]
    exact ⟨trivial,trivial,by omega,cap,by omega,le_rfl⟩
  next =>
    dsimp only [Buffered.Safe]
    exact ⟨eq,dis,by omega,by omega,by omega,by omega⟩

def logs (v : Fin n) (E : ℕ → Arc n) : ℕ → Pair (Fin n)
  | 0 => ⟨emptyLog v,emptyLog v,0⟩
  | i+1 => step v (logs v E i) (E i)

theorem logs_ok (v : Fin n) (E : ℕ → Arc n) (i : ℕ) :
    (logs v E i).graph = play E i ∧ Buffered.Safe (n^2) (logs v E i) := by
  induction i with
  | zero =>
    have p : 0 < n^2 := Nat.pow_pos (Nat.zero_lt_of_lt v.isLt)
    have empty : (emptyLog v).now = ∅ := rfl
    simp [logs,Pair.graph,Buffered.Safe,empty,p,play,show (emptyLog v).len = 0 from rfl]
  | succ i ih =>
    rw [logs,play,← ih.1]
    exact step_ok _ _ _ ih.2

end DynamicSpanners.Regroup.Link.Cycle
