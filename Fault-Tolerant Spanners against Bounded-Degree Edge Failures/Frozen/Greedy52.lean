prelude
import Halve52
namespace Repair52
open JointCover Host Fabric
variable {V E A : Type} [DecidableEq E] [DecidableEq A]
  {phys : E → V × V} {g : A → V × V} {G : List E} {H : Nat}

def searchSpec (phys : E → V × V) (H : Nat)
    (find : List E → V × V → Option (List E)) :=
  ∀ G z, match find G z with
    | none => ¬ AtMost phys G H z
    | some p => Connects phys G H z p

def sweep (G : List E) (g : A → V × V) (find : List E → V × V → Option (List E)) :
    List A → Pass A E
  | [] => ⟨[],[],fun _ => []⟩
  | a::D =>
    let r := sweep G g find D
    match find (avoid G (r.done.flatMap r.path)) (g a) with
    | none => ⟨r.done,a::r.rest,r.path⟩
    | some p => ⟨a::r.done,r.rest,fun z => if z=a then p else r.path z⟩

theorem correct {find : List E → V × V → Option (List E)} (ok : searchSpec phys H find)
    (D : List A) (nd : D.Nodup) : let r := sweep G g find D
    Round phys G g D r.done r.rest r.path H := by
  induction D with
  | nil => rw [sweep];exact ⟨.nil,⟨by simp,fun _ => Nat.zero_le _⟩,by simp⟩
  | cons a D ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp nd
    obtain ⟨hp,he,hfar⟩ := ih hnd
    let U := (sweep G g find D).done
    let R := (sweep G g find D).rest
    let b := (sweep G g find D).path
    have cert := ok (avoid G (U.flatMap b)) (g a)
    rw [sweep]
    cases res : find (avoid G (U.flatMap b)) (g a) with
    | none =>
      rw [res] at cert
      change (U++a::R).Perm (a::D) ∧ _ ∧ _
      exact ⟨List.perm_middle.trans (.cons _ hp),he,by simpa [U,R,b] using
        (show (¬ AtMost phys (avoid G (U.flatMap b)) H (g a)) ∧
          ∀ z ∈ R, ¬AtMost phys (avoid G (U.flatMap b)) H (g z) from ⟨cert,hfar⟩)⟩
    | some p =>
      rw [res] at cert
      obtain ⟨ht,hl,hs⟩ := cert
      let b' := fun z => if z = a then p else b z
      have hneq : ∀ z ∈ U, z ≠ a := by
        intro z hz h
        exact hna (h ▸ hp.mem_iff.mp (List.mem_append.mpr (.inl hz)))
      have heq : (a::U).flatMap b' = p ++ U.flatMap b := by
        have h : U.flatMap b' = U.flatMap b := by
          rw [List.flatMap_def,List.flatMap_def]
          exact congrArg List.flatten (List.map_inj_left.mpr (fun z hz => by simp [b',hneq z hz]))
        rw [List.flatMap_cons,h]
        simp [b']
      change Round phys G g (a::D) (a::U) R b' H
      refine ⟨.cons _ hp,⟨?_,?_⟩,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · simpa [b'] using (show Connects phys G H (g z) p from
            ⟨ht,hl,fun e h => (avoid_iff.mp (hs e h)).1⟩)
        · rw [show b' z=b z by simp [b',hneq z hz]];exact he.1 z hz
      · intro e
        rw [heq,appMass]
        by_cases h : e ∈ p
        · rw [no_hit (avoid_iff.mp (hs e h)).2,Nat.add_zero]
          exact Nat.le_trans (hit_length _ _) hl
        · rw [no_hit h,Nat.zero_add]
          exact he.2 e
      · intro z hz h
        rw [heq] at h
        apply hfar z hz
        apply enlarge _ (Nat.le_refl _) h
        intro e hm
        obtain ⟨hG,hN⟩ := avoid_iff.mp hm
        exact avoid_iff.mpr ⟨hG,fun h' => hN (List.mem_append.mpr (.inr h'))⟩
end Repair52
