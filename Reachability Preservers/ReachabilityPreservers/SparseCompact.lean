import ReachabilityPreservers.SparseLocal
namespace ReachabilityPreservers.MDGC.Sparse
open Finset
variable {V : Type*} [LinearOrder V]

def pair (t : Tree V) (p : V × V) : List (Row V) :=
  ⟨.paid p,[.aux (p,false) []]⟩ :: ⟨.paid p,[.aux (p,true) []]⟩ ::
    (block (p,false) [] none t ++ block (p,true) [] none t)

theorem pair_iff (x : Assignment V) (t : Tree V) (p : V × V) :
    ok x (pair t p) ↔ x.gain p ≤ x.level (p,false) [] ∧ x.gain p ≤ x.level (p,true) [] ∧
      ok x (block (p,false) [] none t) ∧ ok x (block (p,true) [] none t) := by
  rw [pair,ok_cons,ok_cons,ok_append]
  simp [holds,eval]

def actual (t : Tree V) (x : Rates) : Assignment V :=
  ⟨x,fun i => levels x i [] none t,fun p =>
    min (load (false,p.1) 1 (fill x [] t)) (load (true,p.2) 1 (fill x [] t))⟩

theorem exact_pair (t : Tree V) (x : Rates) (p : V × V) : ok (actual t x) (pair t p) := by
  have b (i : Item V) : ok (actual t x) (block i [] none t) :=
    tight _ _ _ _ _ fun _ => by simp [actual]
  rw [pair_iff]
  refine ⟨?_,?_,b _,b _⟩ <;> simp [actual,root_eq,key,Sep.read]

variable [Fintype V]

def localRows (t : Tree V) (Q : Graph V) :=
  boxes [] none t ++ (Network.edges Q).flatMap (pair t)

def rows (t : Tree V) (Q : Graph V) : List (Row V) :=
  ⟨.cap none,(Network.edges Q).map Term.paid⟩ :: localRows t Q

theorem full_iff (x : Assignment V) (t : Tree V) (Q : Graph V) :
    check x (rows t Q) = true ↔ (1 ≤ ∑ p ∈ Q, x.gain p) ∧
      nested 1 (fill x.gate [] t) ∧ ∀ p ∈ Q, ok x (pair t p) := by
  obtain ⟨n,e,_⟩ := Sep.listing Q
  rw [check_iff,rows,ok_cons,localRows,ok_append,box_ok]
  have w := List.sum_toFinset x.gain n
  rw [e] at w
  rw [w]
  simp only [holds,eval,List.map_map,Function.comp_def,Sep.read,ok,List.mem_flatMap,
    Network.mem_edges]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h p m r a => h r ⟨p,m,a⟩,fun h r ⟨p,m,a⟩ => h p m r a⟩)

theorem project {x : Assignment V} {t : Tree V} {Q : Graph V}
    (ok : check x (rows t Q) = true) :
    nested 1 (fill x.gate [] t) ∧ 1 ≤ funds (fill x.gate [] t) Q := by
  obtain ⟨m,n,h⟩ := (full_iff _ _ _).mp ok
  refine ⟨n,m.trans (sum_le_sum ?_)⟩
  intro p b
  obtain ⟨u,v,l,r⟩ := (pair_iff _ _ _).mp (h p b)
  exact le_min (u.trans (upper _ _ _ _ _ l)) (v.trans (upper _ _ _ _ _ r))

theorem lift_iff (t : Tree V) (Q : Graph V) (x : Rates) :
    check (actual t x) (rows t Q) = true ↔ nested 1 (fill x [] t) ∧ 1 ≤ funds (fill x [] t) Q :=
  ⟨fun e => project e,fun ⟨n,b⟩ => (full_iff _ _ _).mpr ⟨b,n,fun p _ => exact_pair t x p⟩⟩

theorem projection (t : Tree V) (Q : Graph V) (x : Rates) :
    (∃ y, y.gate = x ∧ check y (rows t Q) = true) ↔
      (treeLP t Q).feasible x := by
  have m : (treeLP t Q).feasible x ↔ nested 1 (fill x [] t) ∧ 1 ≤ funds (fill x [] t) Q :=
    and_congr (boundsList_iff t [] (fun _ => 1) x) (list_norm t Q x)
  rw [m]
  exact ⟨fun ⟨y,e,h⟩ => e ▸ project h,fun h => ⟨actual t x,rfl,(lift_iff _ _ _).mpr h⟩⟩
end ReachabilityPreservers.MDGC.Sparse
