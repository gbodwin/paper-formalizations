import WeightedAdditive.Certificates
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}


theorem Path.both {u v : V} (p : Path G F x y a i A Z) (mem : s(u,v) ∈ A) :
    u ∈ Z ∧ v ∈ Z := by
  induction p with
  | nil => simp at mem
  | step e q ih =>
    rcases mem_insert.mp mem with eq|h
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [q.ends.1]
    exact ⟨mem_insert_of_mem (ih h).1,mem_insert_of_mem (ih h).2⟩

theorem Path.exactCost (p : Path G F x y a i A Z) (tight : Tight G x y a) :
    #(A \ F) = i := by
  induction p with
  | nil => simp
  | @step u v w b j D T e q ih =>
    have ne : s(u,v) ∉ D := by
      intro h
      obtain ⟨a,c,_,_,_,_,_,_,l,r,eq,_⟩ := q.cut (q.both h).1
      linarith [tight _ (r.use r.sub),l.nn,G.pos _ e]
    have ht : Tight G v w b := by
      intro c p
      linarith [tight _ ((Can.edge e e).add p)]
    by_cases h : s(u,v) ∈ F
    · simp [insert_sdiff_of_mem,h,miss,ih ht]
    rw [insert_sdiff_of_notMem _ h,card_insert_of_notMem (fun e => ne (mem_sdiff.mp e).1),ih ht]
    simp [miss,h,Nat.add_comm]

end WA
