import PathDiscrepancy.Ordered
import Mathlib.Data.List.Induction

/-! The ordered split in [21], specialized to the approved hard families.
The projection forgets the in/out flag and contracts each internal traversal. -/
namespace PathDiscrepancy.Ordered
open Finset
variable {V : Type*} [DecidableEq V]

def project : List (V × Bool) → List V
  | [] => []
  | [x] => [x.1]
  | x::y::t => if x.1 = y.1 then project (y::t) else x.1 :: project (y::t)

theorem project_cons (x : V × Bool) (t : List (V × Bool)) :
    ∃ b, project (x::t) = x.1 :: b := by
  induction t generalizing x with
  | nil => exact ⟨[], rfl⟩
  | cons y t ih =>
    obtain ⟨b,e⟩ := ih y
    rw [project, e]
    split
    · next h => exact ⟨b, by rw [h]⟩
    · exact ⟨y.1::b,rfl⟩

theorem project_last (q : List (V × Bool)) :
    (project q).getLast? = q.getLast?.map Prod.fst := by
  induction q using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y t _ ih =>
    rw [project, List.getLast?_cons_cons, ← ih y]
    split
    · rfl
    · obtain ⟨b,e⟩ := project_cons y t
      rw [e, List.getLast?_cons_cons]

theorem project_length (q : List (V × Bool)) : (project q).length ≤ q.length := by
  induction q using List.twoStepInduction with
  | nil => exact le_rfl
  | singleton => exact le_rfl
  | cons_cons x y t _ ih =>
    have h := ih y
    rw [project]
    split <;> simp only [List.length_cons] at * <;> omega

variable {S E : Finset V} {G : Finset (V × V)} {l : V → ℕ}

def baseAdj (G : Finset (V × V)) (l : V → ℕ) (x y : V) : Prop :=
  ((x,y) ∈ G ∧ l x < l y) ∨ ((y,x) ∈ G ∧ l y < l x)

theorem connector {x y : V} (ne : x ≠ y)
    (h : (x,y) ∈ splitEdges S G l) : (y,x) ∈ G ∧ l y < l x := by
  rcases mem_union.mp h with h|h
  · exact (ne ((internal_iff _ _ _).mp h).1).elim
  obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp h
  have ea : a = y := congrArg Prod.snd e
  have eb : b = x := congrArg Prod.fst e
  subst a b
  exact mem_filter.mp hab

theorem project_chain {q : List (V × Bool)}
    (h : q.IsChain (adj (splitEdges S G l))) : (project q).IsChain (baseAdj G l) := by
  induction q using List.twoStepInduction with
  | nil => exact .nil
  | singleton => exact .singleton _
  | cons_cons x y t _ ih =>
    obtain ⟨xy,tail⟩ := List.isChain_cons_cons.mp h
    have rest := ih y tail
    rw [project]
    split
    · exact rest
    · next ne =>
      obtain ⟨b,e⟩ := project_cons y t
      rw [e] at rest ⊢
      refine List.isChain_cons_cons.mpr ⟨?_,rest⟩
      unfold adj at xy
      split at xy
      · exact Or.inl (connector (Ne.symm ne) xy.2)
      · exact Or.inr (connector ne xy.2)

/-- Rigidity of a lift. A simple path from the first in-vertex to the last
out-vertex whose projection increases in the common order must be the exact lift.
This rules out skipping an internal edge. -/
theorem forced {s z : V} {t : List (V × Bool)}
    (chain : ((s,false)::t).IsChain (adj (splitEdges S G l)))
    (last : ((s,false)::t).getLast? = some (z,true))
    (nd : ((s,false)::t).Nodup)
    (inc : along G l (project ((s,false)::t))) :
    (s,false)::t = lift (project ((s,false)::t)) := by
  induction t using List.twoStepInduction generalizing s with
  | nil => simp at last
  | singleton y =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at last
    subst y
    have h := (List.isChain_cons_cons.mp chain).1
    by_cases eq : s = z
    · subst z
      simp [project,lift]
    · have lt := (connector eq (show (s,z) ∈ splitEdges S G l from h.2)).2
      simp [project,eq,along] at inc
      omega
  | cons_cons y a t ih _ =>
    obtain ⟨hy,hrest⟩ := List.isChain_cons_cons.mp chain
    change y.2 = true ∧ (s,y.1) ∈ splitEdges S G l at hy
    have e : y = (s,true) := by
      refine Prod.ext ?_ hy.1
      by_contra ne
      have lt := (connector (Ne.symm ne) hy.2).2
      rw [project, show (if (s,false).1 = y.1 then project (y::a::t)
        else (s,false).1 :: project (y::a::t)) = s :: project (y::a::t)
          by simp [Ne.symm ne]] at inc
      obtain ⟨b,eb⟩ := project_cons y (a::t)
      rw [eb] at inc
      exact (Nat.lt_asymm lt (List.isChain_cons_cons.mp inc).1.2)
    subst y
    obtain ⟨ha,ht⟩ := List.isChain_cons_cons.mp hrest
    change a.2 = false ∧ (a.1,s) ∈ splitEdges S G l at ha
    obtain ⟨v,b⟩ := a
    have hb : b = false := ha.1
    subst b
    have ne : s ≠ v := by
      intro eq
      subst v
      exact (List.nodup_cons.mp nd).1 (by simp)
    have proj : project ((s,false)::(s,true)::(v,false)::t) =
        s :: project ((v,false)::t) := by simp [project,ne]
    rw [proj] at inc ⊢
    have tailInc : along G l (project ((v,false)::t)) := List.IsChain.tail inc
    have step := ih ht (by simpa using last) nd.tail.tail tailInc
    exact congrArg (fun xs => (s,false)::(s,true)::xs) step

omit [DecidableEq V] in
theorem lift_nodup {p : List V} (nd : p.Nodup) : (lift p).Nodup := by
  induction p with
  | nil => simp [lift]
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    have no : ∀ b, (x,b) ∉ lift t := by
      intro b
      simp [lift]
      grind
    change ((x,false)::(x,true)::lift t).Nodup
    simp [no,ih ht]

end PathDiscrepancy.Ordered
