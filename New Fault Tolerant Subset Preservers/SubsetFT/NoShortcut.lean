import SubsetFT.ArmWalk
namespace SubsetFT.Attach
open Rect Transfer
variable {n a b g : Nat} {dir : Bool}

namespace Family
open Tag
variable {F : Family n a b g dir} {i r h : Fin a} {j l : Fin b}

variable {H : Rel F.book.nodes.length}
theorem advance {u v : Tag n a b} {m : Nat} (sub : Sub (F.reduced H) F.G)
    (no : ¬Within (F.reduced H) (unit n) (F.s i) (F.t r j) (F.d i r j))
    (arc : F.arc u v) (e : H (F.key u) (F.key v))
    (neq : u ≠ spine r j.val) (_ : v ≠ spine r j.val)
    (w : F.state H i r j u m) : F.state H i r j v (m+1) := by
  have oldStep : ∀ x y, H (F.key (old x)) (F.key (old y)) →
      F.state H i r j (old x) m → F.state H i r j (old y) (m+1) := by
    rintro x y edge (hi|⟨_,q,le⟩)
    · exact Or.inl (by omega)
    exact Or.inr ⟨_,.step q edge,Nat.succ_le_succ le⟩
  rcases arc with a|⟨_,a⟩
  · cases a with
    | base => exact oldStep _ _ e w
    | join h l =>
      rcases w with hi|⟨_,q,le⟩
      · exact Or.inr (Or.inl (by omega))
      exact Or.inl ⟨_,q,by omega⟩
    | next h l p hp =>
      rcases w with ⟨_,q,le⟩|hi|⟨_,k,le⟩
      · exact Or.inl ⟨_,q,by omega⟩
      · exact Or.inr (Or.inl (by omega))
      exact Or.inr (Or.inr ⟨_,k,by omega⟩)
    | top => exact costly sub no w
    | move h z =>
      obtain ⟨hi,k⟩ := w
      refine And.intro (by omega) ?_
      intro eq le
      have ne : z ≠ j.val := fun e => neq (by rw [eq,e])
      have := k eq (by omega)
      omega
  cases a with
  | base => exact oldStep _ _ e w
  | join h l =>
    rcases w with ⟨_,q,le⟩|hi|⟨_,⟨hi,_⟩,le⟩
    · exact Or.inr ⟨_,q,by omega⟩
    · exact Or.inl (by omega)
    exact Or.inl (by omega)
  | next h l p hp =>
    rcases w with ⟨_,q,le⟩|hi|⟨_,k,le⟩
    · exact Or.inl ⟨_,q,by omega⟩
    · exact Or.inr (Or.inl (by omega))
    exact Or.inr (Or.inr ⟨_,k,by omega⟩)
  | top => exact Or.inr (Or.inr ⟨m,w,by omega⟩)
  | move h z =>
    obtain ⟨hi,k⟩ := w
    refine And.intro (by omega) ?_
    intro eq lt
    have := k eq (by omega)
    omega

theorem recover (sub : Sub H F.net) (q : Within (cut H (.vertex (F.key (spine r j.val)))) (unit _)
    (F.start i) (F.goal r) (F.limit i r j)) :
    Within (F.reduced H) (unit n) (F.s i) (F.t r j) (F.d i r j) := by
  have incl : Sub (F.reduced H) F.G := by
    intro x y e
    have k := (sub e).2.2
    rw [Code.inverse (F.old_in _),Code.inverse (F.old_in _)] at k
    exact base k
  apply Classical.byContradiction
  intro no
  obtain ⟨m,w,le⟩ := q
  have z : F.low i r j r b m := Code.invariant (F.old_in (F.s i)) (F.spine_in r (Nat.le_refl _))
    sub (F.state H i r j) (Or.inr ⟨_,.nil,Nat.le_refl _⟩)
    (fun _ _ _ => advance incl no) w
  have := z.2 rfl j.isLt
  unfold limit at le
  omega

def terms (F : Family n a b g dir) :=
  (List.finRange _).filter fun i => ((List.finRange a).map F.start ++ (List.finRange a).map F.goal).contains i

theorem terminals (F : Family n a b g dir) : F.terms.Nodup ∧ F.terms.length ≤ 2*a ∧
    ∀ i, F.start i ∈ F.terms ∧ F.goal i ∈ F.terms := by
  have nd : F.terms.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  refine ⟨nd,?_,?_⟩
  · have h := nd.length_le_of_subset (l₂ := (List.finRange a).map F.start ++ (List.finRange a).map F.goal)
      (fun _ hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
    simp only [List.length_append,List.length_map,List.length_finRange] at h
    omega
  intro i
  constructor
  · exact List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩))⟩
  · exact List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr (List.mem_append_right _
      (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩))⟩

theorem transfer {m : Nat} (hard : F.forces m)
    (pr : Preserves F.net H (unit _) (productPairs F.terms F.terms) (single dir true)) :
    AtLeast dir H m := by
  let inv : Tag n a b → Fin n := fun z => match z with
    | old v => v
    | _ => F.s ⟨0,F.pa⟩
  apply Code.transfer old inv (fun _ => rfl) F.old_in (fun _ _ => base) pr.1
  intro sub
  apply hard _ sub
  intro i r j
  exact recover pr.1 ((pr.2 (.vertex (F.key (spine r j.val))) rfl _ _
    ⟨(F.terminals.2.2 i).1,(F.terminals.2.2 r).2⟩ (F.limit i r j)).mp
    ⟨_,F.path i r j,Nat.le_refl _⟩)
end Family
end SubsetFT.Attach
