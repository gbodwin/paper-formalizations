import SubsetFT.OutFailure
namespace SubsetFT.Outgoing
open Rect Unlabelled Directed
variable {n d m : Nat} {G H : Rel n} {u v r s x t : Fin n} {R S U : Hit.V n}
open Review Select Scale Std
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {a : A} {l : Hit.V n} {p : Fin n → Fin n}

/-- Cut the given list at the very last vertex outside P. The route may
have entered P before, so a first-entry split would not give this statement. -/
theorem splitLast (P : Fin n → Prop) (hs : ¬P s) (ht : P t) (q : route G w t s l a) :
    ∃ y z b c left right,
      l = left ++ z::right ∧ ¬P y ∧ (∀ i, i ∈ z::right → P i) ∧
      route G w y s left b ∧ G y z ∧ route G w t z right c ∧ a = b+w y z+c := by
  suffices ∀ {s l a}, route G w t s l a → (∀ i, i ∈ s::l → P i) ∨
      ∃ y z b c left right, l = left ++ z::right ∧ ¬P y ∧ (∀ i, i ∈ z::right → P i) ∧
        route G w y s left b ∧ G y z ∧ route G w t z right c ∧ a = b+w y z+c from
    (this q).resolve_left (fun h => hs (h _ List.mem_cons_self))
  intro j k
  induction k generalizing j with
  | nil =>
    rintro _ ⟨rfl,_⟩
    exact .inl (by simpa)
  | cons i k ih =>
    rintro _ ⟨e,d,r,rfl⟩
    rcases ih r with all|⟨y,z,b,c,left,right,eq,no,h,beg,g,tail,rfl⟩
    · by_cases pj : P j
      · exact .inl (fun v hv => (List.mem_cons.mp hv).elim (fun a => a.symm ▸ pj) (all _))
      exact .inr ⟨j,i,0,d,[],k,rfl,pj,all,⟨rfl,rfl⟩,e,r,by rw [SubsetFT.zero_add]⟩
    exact .inr ⟨y,z,w j i+b,c,i::left,right,by rw [eq];rfl,no,h,⟨e,_,beg,rfl⟩,g,tail,
      by simp only [assoc]⟩

theorem outsideVia (dag : DAG G) (offset : ∃ c, Nonnegative G (adjust G c w))
    (out : Out G (tree G p) w s) (no : ¬Below G w s p x v)
    (path : Walk G w s v a) : Via G (tree G p) w s v (.vertex x) := by
  obtain ⟨b,h⟩ := existsBest dag (fun _ _ e => e) offset path
  refine ⟨b,h,?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,j,l,_,_,r,eq⟩ := split_best out.1 h (out.2 h)
    (fun u v e f => vertexMark x u v (fun k => f ⟨e,k⟩)) bad
  exact no ⟨i,j,l,r,eq ▸ h⟩
end SubsetFT.Outgoing
