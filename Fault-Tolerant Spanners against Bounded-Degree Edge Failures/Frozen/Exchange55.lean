prelude
import Splice55
namespace Splice55
open JointCover Fabric
variable {V E : Type} {g : E → V × V} [DecidableEq E] {F : List E} {P : Plan E E} {d c : Nat}

theorem exchange (cap : valid g F d c P) (lt : c<d) {u e : E} {p : List E}
    (hp : (u,p) ∈ P) (hf : e ∈ F) (m : e ∈ p) (ne : u≠e) :
    ∃ Q, valid g F d c Q ∧ (∀ w, mass (used Q) w = mass (used P) w) ∧
      (Q.map Prod.fst).Perm (P.map Prod.fst) ∧ mass Q effort < mass P effort := by
  obtain ⟨q,hq,nq⟩ := spare cap lt hf
  obtain ⟨r,t,a⟩ := replace (cap.1 _ hp) m (cap.1 _ hq)
  have n : (e,q)≠(u,p) := by intro h;exact ne (congrArg Prod.fst h).symm
  have b := List.perm_cons_erase ((List.mem_erase_of_ne n).mpr hq : (e,q) ∈ P.erase (u,p))
  have pm := (List.perm_cons_erase hp).trans (List.Perm.cons _ b)
  let rest := (P.erase (u,p)).erase (e,q)
  let Q := (u,r)::(e,[e])::rest
  have eq (w : E → Nat) : mass (used Q) w = mass (used P) w := by
    rw [used,used,mjoin,mjoin,perm pm]
    simp only [Q,rest,mcons,mnil]
    change mass r w + (w e + 0 + _) = mass p w + (mass q w + _) 
    rw [Nat.add_zero,← Nat.add_assoc,a,Nat.add_assoc]
  have ids : (Q.map Prod.fst).Perm (P.map Prod.fst) := (pm.map Prod.fst).symm
  refine ⟨Q,⟨?_,?_,?_⟩,eq,ids,?_⟩
  · intro j h
    rcases List.mem_cons.mp h with rfl|h
    · exact t
    rcases List.mem_cons.mp h with rfl|h
    · exact .step e
    exact cap.1 _ (pm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  · intro x hx
    have hh := cap.2.1 x hx
    rw [perm pm] at hh
    exact hh
  · intro x;rw [eq];exact cap.2.2 _
  · rw [perm pm]
    have np : p≠[u] := by intro h;subst p;exact ne (List.mem_singleton.mp m).symm
    simp [Q,rest,effort,nq,np]
    split <;> omega

theorem clearing {P : Plan E E} (cap : valid g F d c P) (lt : c<d) :
    ∃ Q, valid g F d c Q ∧ (∀ w, mass (used Q) w = mass (used P) w) ∧
      (Q.map Prod.fst).Perm (P.map Prod.fst) ∧ independent F Q := by
  by_cases done : independent F P
  · exact ⟨P,cap,fun _ => rfl,.refl _,done⟩
  have pick : ∃ j ∈ P, ∃ e ∈ F, e ∈ j.2 ∧ j.1 ≠ e := by
    apply Classical.byContradiction
    intro no
    apply done
    intro j h e m a
    exact Classical.byContradiction (fun ne => no ⟨j,h,e,m,a,ne⟩)
  obtain ⟨⟨u,p⟩,hp,e,hf,m,n⟩ := pick
  obtain ⟨R,b,h,pm,l⟩ := exchange cap lt hp hf m n
  obtain ⟨Q,z,v,s,k⟩ := clearing b lt
  exact ⟨Q,z,fun w => (v w).trans (h w),s.trans pm,k⟩
termination_by mass P effort
end Splice55
