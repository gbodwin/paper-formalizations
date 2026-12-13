import OnlineReachabilityPreservers.ReturnCorridor
import OnlineReachabilityPreservers.CascadeLeg

/-! Two returns may use the same auxiliary path. A route going in
the opposite direction determines the permissible order at the first
common path and lets us shorten their concatenation. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}
  {a b c d : V} {A B C D : List I} {k : ℕ}

private theorem common (A B : List I) (meet : ¬ List.Disjoint A B) :
    ∃ L i R F G, A = L ++ i :: R ∧ B = F ++ i :: G ∧ List.Disjoint L B := by
  classical
  induction A with
  | nil => exact (meet (by simp)).elim
  | cons a A ih =>
    by_cases hit : a ∈ B
    · obtain ⟨l,r,eq⟩ := List.append_of_mem hit
      exact ⟨[],a,A,l,r,rfl,eq,by simp⟩
    obtain ⟨L,i,R,F,G,e,f,avoid⟩ := ih (fun ok => meet (List.disjoint_cons_left.mpr ⟨hit,ok⟩))
    exact ⟨a::L,i,R,F,G,by rw [e];rfl,f,List.disjoint_cons_left.mpr ⟨hit,avoid⟩⟩

private theorem peel {L R : List I} {i : I} (r : Route rows a b (L ++ i :: R)) :
    ∃ u v, Before rows i u v ∧ Route rows a u L ∧ Route rows v b R := by
  induction L generalizing a with
  | nil =>
    cases r with
    | cons step tail => exact ⟨_,_,step,.nil _,tail⟩
  | cons j l ih =>
    cases r with
    | cons step tail =>
      obtain ⟨u,v,cmp,front,last⟩ := ih tail
      exact ⟨u,v,cmp,.cons step front,last⟩

/-- The forward route C and the intervening route D need not be
disjoint. A and B can intersect at arbitrarily many labels. -/
theorem Route.splice (free : BridgeFree (Before rows) k)
    (left : Route rows a b A) (mid : Route rows b c D) (right : Route rows c d B)
    (front : Route rows d a C)
    (ac : (A ++ C).Nodup) (bc : (B ++ C).Nodup)
    (ad : (A ++ D).Nodup) (db : (D ++ B).Nodup)
    (small : A.length + B.length + C.length ≤ k) :
    ∃ E, Route rows a d E ∧ E.Nodup ∧ E.Sublist (A ++ D ++ B) := by
  by_cases ok : List.Disjoint A B
  · exact ⟨_,(left.append mid).append right,List.nodup_append'.mpr
      ⟨ad,(List.nodup_append'.mp db).2.1,List.disjoint_append_left.mpr
        ⟨ok,(List.nodup_append'.mp db).2.2⟩⟩,.refl _⟩
  obtain ⟨L,i,R,F,G,rfl,rfl,apart⟩ := common _ _ ok
  obtain ⟨u,v,first,frontPart,_⟩ := peel left
  obtain ⟨w,z,last,_,suffix⟩ := peel right
  obtain ⟨na,nc,da⟩ := List.nodup_append'.mp ac
  obtain ⟨nb,_,db'⟩ := List.nodup_append'.mp bc
  obtain ⟨nl,_,_⟩ := List.nodup_append'.mp na
  obtain ⟨off,ng⟩ := List.nodup_cons.mp (List.nodup_append'.mp nb).2.1
  have lg : List.Disjoint L (i::G) := (List.disjoint_append_right.mp apart).2
  have lc := (List.disjoint_append_left.mp da).1
  have igc := (List.disjoint_append_left.mp db').2
  have order : (rows i).idxOf u ≤ (rows i).idxOf z := by
    by_contra! lt
    have uniq : (G ++ C ++ L).Nodup := List.nodup_append'.mpr
      ⟨(List.nodup_cons.mp (List.nodup_append'.mpr ⟨List.nodup_cons.mpr ⟨off,ng⟩,nc,igc⟩ :
        ((i::G) ++ C).Nodup)).2,nl,List.Disjoint.symm (List.disjoint_append_right.mpr
          ⟨(List.disjoint_cons_right.mp lg).2,lc⟩)⟩
    have avoid : i ∉ G ++ C ++ L := by
      simp only [List.mem_append,not_or]
      exact ⟨⟨off,(List.disjoint_cons_left.mp igc).1⟩,(List.disjoint_cons_right.mp lg).1⟩
    refine ((suffix.append front).append frontPart).forbidden uniq avoid
      (show Before rows i z u from ⟨last.2.1,first.1,lt⟩) ?_ free
    simp only [List.length_append,List.length_cons] at small ⊢
    omega
  obtain ⟨E,path,sub⟩ := frontPart.join_on_row suffix first.1 last.2.1 order
  have nd := List.nodup_append'.mpr ⟨nl,List.nodup_cons.mpr ⟨off,ng⟩,lg⟩
  have one : (L ++ [i]).Sublist ((L ++ i::R) ++ D) :=
    ((List.Sublist.cons_cons i (List.nil_sublist R)).append_left L).trans (List.sublist_append_left _ _)
  have two : G.Sublist (F ++ i :: G) :=
    (List.sublist_cons_of_sublist _ (.refl _)).trans (List.sublist_append_right _ _)
  have both := one.append two
  rw [List.append_assoc,List.singleton_append] at both
  exact ⟨_,path,sub.nodup nd,sub.trans both⟩

end OnlineReachabilityPreservers.Detour
