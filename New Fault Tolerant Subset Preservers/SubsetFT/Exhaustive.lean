import SubsetFT.Assembly
namespace SubsetFT.Select
variable {n : Nat} {s : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p lastQ : Fin n → Fin n} {S : Hit.V n} {B : Edges n}

theorem prune {α : Type} (P : α → Prop) (L : List α) :
    ∃ C : List α, C.Nodup ∧ ∀ i, i ∈ C ↔ i ∈ L ∧ P i := by
  classical
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨C,nd,h⟩ := ih
    by_cases k : P a ∧ a ∉ C
    · refine ⟨a::C,List.nodup_cons.mpr ⟨k.2,nd⟩,?_⟩
      intro i
      simp only [List.mem_cons,h]
      grind
    refine ⟨C,nd,?_⟩
    intro i
    simp only [h,List.mem_cons]
    have := h a
    grind

theorem exhaustive21 (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (out : Out G (tree G p) w s) (base : Trees G w p B S) (nd : S.Nodup)
    (hp : Intersections (Below G w s p) lastQ) :
    ∃ H, Sub H G ∧ AtMost true H (7*n*height n) ∧
      ∀ t z l, Record G w s p S (fun x j => lastQ x = j) t z l →
        l.length ≤ n/S.length → ContainsOn (fun u v => (u,v) ∈ B ∨ H u v) s l := by
  let P := fun i : Index n => Record G w s p S (fun x j => lastQ x = j) i.1 i.2.1 i.2.2 ∧
      i.2.2.length ≤ n/S.length
  obtain ⟨M,_,all⟩ := perSource pos un out hp S (n/S.length)
  obtain ⟨C,ndC,mem⟩ := prune P M
  obtain ⟨H,cov,E,edges,len⟩ := lemma21 pos sym un out base nd hp C ndC
    (fun i h => ((mem i).mp h).2)
  refine ⟨fun u v => G u v ∧ H u v,fun _ _ e => e.1,⟨E,fun _ _ e => edges e.2,len⟩,?_⟩
  intro t z l h k u v a
  have ⟨ht,x,d,eq,_,_,orig,now,ne⟩ := h
  have m : (t,z,l) ∈ M := by
    rw [← eq]
    exact all _ ht x l d orig now ne k
  obtain ⟨_,r,_⟩ := now
  exact (cov _ ((mem _).mpr ⟨m,h,k⟩) _ _ a).imp id (fun e => ⟨(arcIn r a).1,e⟩)
end SubsetFT.Select
