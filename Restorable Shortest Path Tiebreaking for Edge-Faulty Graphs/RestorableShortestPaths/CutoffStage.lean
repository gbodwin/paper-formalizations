import RestorableShortestPaths.CutoffGroups
import Mathlib.Data.Finset.Max

namespace RestorableShortestPaths.Cutoff
variable {V : Type*} {D : Frame V} {s y : V} {p r : Route V} {h i j : Nat}
  {e : Arc V} {A B : Finset V}

def New (D : Frame V) (A : Finset V) (j h : Nat) (e : Arc V) :=
  Hard D A j h e ∧ ∀ k, k < j → ¬ Possible D k h e

theorem New.swap (hp : New D A j h e) : New D A j h e.swap := by
  simpa only [New,Hard,Possible,Saved,avoids_swap] using hp

theorem earliest (bad : Hard D A i h e) : ∃ j ≤ i, j ≤ h ∧ New D A j h e := by
  classical
  have ex : ∃ k, Possible D k h e := ⟨i,bad.1⟩
  have le := Nat.find_min' ex bad.1
  have poss := Nat.find_spec ex
  refine ⟨_,le,?_,⟨poss,fun z => bad.2 (z.mono (Finset.Subset.refl _) le le_rfl)⟩,
    fun _ => Nat.find_min ex⟩
  obtain ⟨p,⟨k,_,s,hs,w,len⟩,av⟩ := poss
  exact (Nat.find_min' ex (show Possible D k h e from
    ⟨p,⟨k,le_rfl,s,hs,w,len⟩,av⟩)).trans (by omega)

theorem latest (ex : ∃ i e, Hard D A i h e) :
    ∃ j, (∃ e, New D A j h e) ∧ ∀ i e, New D A i h e → i ≤ j := by
  classical
  let I := (Finset.range (h+1)).filter fun j => ∃ e, New D A j h e
  obtain ⟨i,e,bad⟩ := ex
  obtain ⟨k,_,le,hk⟩ := earliest bad
  have ne : I.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),e,hk⟩⟩
  obtain ⟨j,hj,hi⟩ := I.exists_max_image id ne
  refine ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
  intro m f hm
  obtain ⟨k,hk,le,hnew⟩ := earliest hm.1
  have eq : m=k := by
    by_contra hne
    exact hm.2 k (by omega) hnew.1.1
  subst m
  exact hi k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),f,hm⟩)

theorem nominal (ex : ∃ i p, Fits D i h p) :
    ∃ s r y, Shortest D.J s D.t r ∧ Ends r y D.t ∧ ∀ i p, Fits D i h p → Fits D i h r := by
  classical
  obtain ⟨p,⟨k,hk,s,hs,w,len⟩⟩ := Nat.find_spec ex
  obtain ⟨r,hr⟩ := w.reach.shortest
  obtain ⟨y,hy⟩ := final_arc hr.walk (fun eq => D.proper k s hs
    (Walk.nil_eq (eq ▸ hr.walk : Walk D.J s D.t [])))
  exact ⟨s,r,y,hr,hy,fun _ q hq =>
    ⟨k,hk.trans (Nat.find_min' ex ⟨q,hq⟩),s,hs,hr.walk,(Nat.add_le_add_left (hr.min _ w) k).trans len⟩⟩

variable [DecidableEq V]

theorem step_groups (ear : Earlier D A h) (hs : Shortest D.J s D.t r)
    (last : Ends r y D.t) (hy : y ∈ A)
    (all : ∀ i p, Fits D i h p → Fits D i h r) :
    ∃ B : Finset V, A ⊆ B ∧ B.card ≤ A.card+2 ∧
      ∀ i e, Possible D i h e → Saved D B i h e := by
  by_cases any : ∃ i e, Hard D A i h e
  case neg =>
    exact ⟨A,Finset.Subset.refl _,by omega,fun i e hp =>
      Classical.byContradiction fun n => any ⟨i,e,hp,n⟩⟩
  obtain ⟨j,⟨d,newD⟩,maxi⟩ := latest any
  have hit (e : Arc V) (bad : Hard D A j h e) : e ∈ r ∨ e.swap ∈ r := by
    obtain ⟨p,hp,_⟩ := bad.1
    exact not_avoids.mp (fun av => bad.2 ⟨r,all j p hp,av,y,hy,last⟩)
  have existsOn : ∃ e ∈ r, New D A j h e := by
    rcases hit d newD.1 with hm|hm
    · exact ⟨d,hm,newD⟩
    · exact ⟨_,hm,newD.swap⟩
  obtain ⟨a,g,q,rfl,ng,rest⟩ := first_member (New D A j h) existsOn
  obtain ⟨sho,av,_⟩ := cut_shortest hs
  have bar : Barrier D j h g q := ⟨sho,av,ng.2⟩
  obtain ⟨z,hz⟩ := bar.lower ear last hy
  obtain ⟨p,hp,ag⟩ := ng.1.1
  obtain ⟨x,hx⟩ := hp.last
  let B := insert x (insert z A)
  have sub : A ⊆ B := fun _ hm => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
  have bound : B.card ≤ A.card+2 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) 1)
  have same (e : Arc V) (ne : New D A j h e) (hm : e ∈ a++g::q) :
      Saved D B j h e :=
    ⟨p,hp,before_rest hs last hy ng.1 hp ag (rest e hm ne),x,Finset.mem_insert_self ..,hx⟩
  refine ⟨B,sub,bound,?_⟩
  intro i e he
  by_cases old : Saved D A i h e
  · exact old.mono sub le_rfl le_rfl
  obtain ⟨k,le,_,nk⟩ := earliest (show Hard D A i h e from ⟨he,old⟩)
  suffices saved : Saved D B k h e from saved.mono (Finset.Subset.refl _) le le_rfl
  rcases (maxi k e nk).eq_or_lt with rfl|lt
  · rcases hit e nk.1 with hm|hm
    · exact same e nk hm
    · simpa using (same _ nk.swap hm).swap
  · exact (hz k lt e nk.1).mono (Finset.subset_insert ..) le_rfl le_rfl

theorem step (D : Frame V) (ear : Earlier D A h) :
    ∃ B : Finset V, A ⊆ B ∧ B.card ≤ A.card+3 ∧
      ∀ i e, Possible D i h e → Saved D B i h e := by
  by_cases ex : ∃ i p, Fits D i h p
  · obtain ⟨s,r,y,hs,last,all⟩ := nominal ex
    have sub : A ⊆ insert y A := Finset.subset_insert ..
    have ear' : Earlier D (insert y A) h :=
      fun i e d hd hp => (ear i e d hd hp).mono sub le_rfl le_rfl
    obtain ⟨B,sb,lb,good⟩ := step_groups ear' hs last (Finset.mem_insert_self ..) all
    have := Finset.card_insert_le y A
    exact ⟨B,sub.trans sb,by omega,good⟩
  refine ⟨A,Finset.Subset.refl _,by omega,?_⟩
  rintro i e ⟨p,hp,_⟩
  exact (ex ⟨i,p,hp⟩).elim

/-- At most three additional final edges per integer budget, jointly
over all cutoffs and all orientations of the remaining fault. -/
theorem interval (D : Frame V) (d : Nat)
    (lower : ∀ i h p, Fits D i h p → d ≤ h) (b : Nat) :
    ∃ A : Finset V, A.card ≤ 3*b ∧ Earlier D A (d+b) := by
  induction b with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    rintro i e h lt ⟨p,hp,_⟩
    have := lower i h p hp
    omega
  | succ b ih =>
    obtain ⟨A,ha,ear⟩ := ih
    obtain ⟨B,sub,hB,good⟩ := step D ear
    refine ⟨B,by omega,?_⟩
    intro i e h lt poss
    rcases (show h ≤ d+b by omega).eq_or_lt with rfl|l
    · exact good i e poss
    · exact (ear i e h l poss).mono sub le_rfl le_rfl

end RestorableShortestPaths.Cutoff
