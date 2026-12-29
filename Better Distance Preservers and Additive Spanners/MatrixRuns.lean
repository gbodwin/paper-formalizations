import GreedyRate
namespace Better.Greedy
open Better.Matrix
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {π : Table G}
    {P : Arcs (Fin n)} {H : SimpleGraph (Fin n)} {r a : ℕ}

/-- Calls in round order and the exact residual demand set. -/
inductive Calls (π : Table G) (k : ℕ) :
    Arcs (Fin n) → List (List (Arc n)) → Arcs (Fin n) → Prop
  | done {P : Arcs (Fin n)} (stop : (rest π P).edgeSet.ncard ≤ 4*n*k) :
      Calls π k P [] P
  | step {P R : Arcs (Fin n)} {cs : List (List (Arc n))}
      (active : 4*n*k < (rest π P).edgeSet.ncard)
      (b : Batch π P k) (near : Heavy (used π P) b.S k)
      (ps : List (Arc n)) (pairs : ps.toFinset = b.splitPairs)
      (more : Calls π k (P \ b.Q) cs R) : Calls π k P (ps::cs) R

def assemble (es : List (Arc n)) (L : SimpleGraph (Fin n)) (cs : List (List (Arc n))) :
    SimpleGraph (Fin n) :=
  cs.foldr (fun ps J => J ⊔ decode n (run es ps).table) L

theorem Scheduled.realized (es : List (Arc n))
    (s : Scheduled π k (fun _ => es.map und) P H r a) :
    ∃ cs R, Calls π k P cs R ∧ H = assemble es (rest π R) cs ∧ cs.length = r ∧
      (cs.map (fun ps => ps.toFinset.card)).sum = a := by
  induction s with
  | stop small => exact ⟨[],_,.done (by simpa using small),rfl,rfl,rfl⟩
  | next large b near _ ih =>
    obtain ⟨cs,R,more,eq,len,total⟩ := ih
    let ps := b.splitPairs.toList
    have pair : ps.toFinset = b.splitPairs := Finset.toList_toFinset _
    refine ⟨ps::cs,R,.step (by simpa using large) b near ps pair more,?_,by simp [len],?_⟩
    · rw [assemble,List.foldr_cons,(implementation es ps).2.2.1,pair,eq]
      rfl
    simp only [List.map_cons,List.sum_cons,pair,total,Nat.add_comm]

theorem access (es : List (Arc n)) (cs : List (List (Arc n))) :
    (cs.map (fun ps => (run es ps).reads)).sum ≤
      2*es.length*(cs.map (fun ps => ps.toFinset.card)).sum*n^2 ∧
    (cs.map (fun ps => (run es ps).writes)).sum = cs.length*(n^2+4*es.length) := by
  induction cs with
  | nil => simp
  | cons ps cs ih =>
    have m := (implementation es ps).2.2.2.2
    simp only [List.map_cons,List.sum_cons,List.length_cons,m.2,ih.2]
    exact ⟨(Nat.add_le_add m.1 ih.1).trans (by ring_nf;exact le_rfl),by ring⟩

/-- Costs for the deletion routines, including initialization of their tables. -/
theorem matrix (es : List (Arc n)) (π : Table (input es)) (P : Arcs (Fin n)) :
    ∃ k cs R, Best n P.card k ∧ Calls π k P cs R ∧ cs.length*k^2 ≤ P.card ∧
      (cs.map (fun ps => (run es ps).reads)).sum ≤ 4*es.length*P.card*n^2 ∧
      (cs.map (fun ps => (run es ps).writes)).sum = cs.length*(n^2+4*es.length) ∧
      Exact (input es) (assemble es (rest π R) cs) P ∧
      ((assemble es (rest π R) cs).edgeSet.ncard:ℝ) ≤
        18*((n:ℝ)^(2/3:ℝ)*(P.card:ℝ)^(2/3:ℝ) + (n:ℝ)*(P.card:ℝ)^(1/3:ℝ)) := by
  obtain ⟨k,b,_,all⟩ := ten π P
  obtain ⟨J,t,z,s⟩ := schedule π b.1 (fun _ => es.map und) P
  obtain ⟨cs,R,calls,eq,len,total⟩ := s.realized es
  obtain ⟨good,rounds,tasks,sz⟩ := all J t z (s.run (fun _ => (input_eq es).symm))
  rw [Fintype.card_fin] at b sz
  rw [eq] at good sz
  obtain ⟨rd,wr⟩ := access es cs
  refine ⟨k,cs,R,b,calls,by rwa [len],?_,wr,good,sz⟩
  rw [total] at rd
  exact rd.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tasks)).trans
    (by ring_nf;exact le_rfl))
end Better.Greedy
