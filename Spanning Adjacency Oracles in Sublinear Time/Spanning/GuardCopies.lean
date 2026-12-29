import Spanning.GuardTransfer
import Spanning.PackedCuts

namespace Spanning.Lower.Guard
open Finset
variable {n b N p q : ℕ} (L : Fin b × Vertex n ≃ Vertex N) (x : Boards n b)

def arc (u v : Vertex N) :=
  (L.symm u).1 = (L.symm v).1 ∧
    key (L.symm u).2 (L.symm v).2 ∈ (x (L.symm u).1).graph

theorem arc_comm (u v : Vertex N) : arc L x u v ↔ arc L x v u := by
  unfold arc
  by_cases e : (L.symm u).1 = (L.symm v).1
  · rw [key_swap,e]
  simp [e,Ne.symm e]

theorem arc_ne {u v : Vertex N} (a : arc L x u v) : u ≠ v := by
  rintro rfl
  have t := (x (L.symm u).1).simple _ a.2
  simp [key] at t

open Classical in
noncomputable def copies : Input N where
  graph := univ.filter fun e => e.1 < e.2 ∧ arc L x e.1 e.2
  simple := fun _ h => (mem_filter.mp h).2.1
  neighbors := fun u =>
    ((x (L.symm u).1).neighbors (L.symm u).2).map (fun v => L ((L.symm u).1,v))
  unique := by
    intro u
    exact ((x _).unique _).map (fun _ _ h => (Prod.mk.inj (L.injective h)).2)
  exactList := by
    intro u v
    have h : (∃ a, a ∈ (x (L.symm u).1).neighbors (L.symm u).2 ∧
        L ((L.symm u).1,a) = v) ↔ arc L x u v := by
      constructor
      · rintro ⟨a,m,rfl⟩
        simpa only [arc,Equiv.symm_apply_apply,true_and] using
          ((x (L.symm u).1).exactList _ _).mp m
      · rintro ⟨e,m⟩
        exact ⟨(L.symm v).2,((x _).exactList _ _).mpr m,by rw [e];simp⟩
    rw [List.mem_map,h,mem_filter]
    simp only [mem_univ,true_and]
    rcases le_total u v with a|a
    · rw [key,min_eq_left a,max_eq_right a]
      exact ⟨fun m => ⟨lt_of_le_of_ne a (arc_ne L x m),m⟩,And.right⟩
    rw [key,min_eq_right a,max_eq_left a,arc_comm L x u v]
    exact ⟨fun m => ⟨lt_of_le_of_ne a (arc_ne L x m),m⟩,And.right⟩

theorem copied (u v : Vertex N) : key u v ∈ (copies L x).graph ↔ arc L x u v := by
  rw [← (copies L x).exactList]
  change v ∈ ((x (L.symm u).1).neighbors (L.symm u).2).map
    (fun a => L ((L.symm u).1,a)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨a,m,rfl⟩
    simpa only [arc,Equiv.symm_apply_apply,true_and] using
      ((x (L.symm u).1).exactList _ _).mp m
  · rintro ⟨e,m⟩
    exact ⟨(L.symm v).2,((x _).exactList _ _).mpr m,by rw [e];simp⟩

def source : Probe N → Fin b
  | .degree u | .entry u _ | .matrix u _ => (L.symm u).1

def query (a : Probe N) : Probe n × (ℕ → ℕ) :=
  match a with
  | .degree u => (.degree (L.symm u).2,id)
  | .entry u i => (.entry (L.symm u).2 i, fun y =>
      if h : y < n then (L ((L.symm u).1,⟨y,h⟩)).val else N)
  | .matrix u v => (.matrix (L.symm u).2 (L.symm v).2,
      fun y => if (L.symm u).1 = (L.symm v).1 then y else 0)

theorem local_reply (a : Probe N) :
    (copies L x).reply a = (query L a).2 ((x (source L a)).reply (query L a).1) := by
  cases a with
  | degree u => simp [Input.reply,Input.degree,copies,query,source]
  | matrix u v =>
    by_cases e : (L.symm u).1 = (L.symm v).1 <;>
      simp [Input.reply,Input.adj,query,source,copied,arc,e]
  | entry u i =>
    simp only [Input.reply,Input.entry,copies,query,source,List.getElem?_map]
    cases ((x (L.symm u).1).neighbors (L.symm u).2)[i]? with
    | none => simp
    | some w => simp [w.isLt]

variable {A : Type}
noncomputable def touched : {p : ℕ} → Tree N A p → Finset (Fin b)
  | _, .done _ => ∅
  | _, .call a f => insert (source L a) (touched (f ((copies L x).reply a)))

theorem touched_size (T : Tree N A p) : (touched L x T).card ≤ p := by
  induction T with
  | done => simp [touched]
  | call a f ih =>
    rw [touched]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (ih _))

theorem frozen (T : Tree N A p) (j : Fin b) (u : j ∉ touched L x T) (I : Input n) :
    T.run (copies L (Function.update x j I)) = T.run (copies L x) := by
  induction T with
  | done => rfl
  | call a f ih =>
    rw [touched,mem_insert,not_or] at u
    have e : (copies L (Function.update x j I)).reply a = (copies L x).reply a := by
      rw [local_reply,local_reply,Function.update_of_ne (Ne.symm u.1)]
    simp only [Tree.run,e,ih _ u.2]

noncomputable def localTree (j : Fin b) : {q : ℕ} → Tree N A q → Tree n A q
  | _,.done y => .done y
  | _,.call a f => .call (query L a).1 fun y =>
    localTree j (f ((query L a).2
      (if source L a = j then y else (x (source L a)).reply (query L a).1)))

theorem local_run (j : Fin b) (I : Input n) (T : Tree N A q) :
    (localTree L x j T).run I = T.run (copies L (Function.update x j I)) := by
  induction T with
  | done => rfl
  | call a f ih =>
    rw [localTree,Tree.run,Tree.run,local_reply]
    by_cases h : source L a = j
    · simp only [h,ite_true,Function.update_self,ih]
    simp only [h,ite_false,Function.update_of_ne h,ih]

/-- The local procedure is specialized only to the exterior and a public
dummy block. The computation of its initial state uses no hidden rows. -/
noncomputable def specialize (dummy : Input n) (T : Program N p q) (j : Fin b) :
    ReaderTree n q :=
  let y := Function.update x j dummy
  fun v w => localTree L y j ((T.run (copies L y)).1 (L (j,v)) (L (j,w)))

theorem special_run (dummy : Input n) (T : Program N p q) (j : Fin b)
    (no : j ∉ touched L x T) (v w : Vertex n) :
    ((specialize L x dummy T j v w).run (x j)).1 = respond (copies L x) T (L (j,v)) (L (j,w)) := by
  simp only [specialize,local_run,Function.update_idem,Function.update_eq_self,
    frozen L x T j no,respond]

end Spanning.Lower.Guard
