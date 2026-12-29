import SubsetFT.Heavy
namespace SubsetFT.Select
open Review Std Scale
variable {n : Nat} {s t x y z : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p lastQ : Fin n → Fin n}

def Maximal (G : Rel n) (w : Cost n A) (s : Fin n) (p lastQ : Fin n → Fin n) :=
  let B := Below G w s p
  let r := tier G w s p
  ∀ x, B x x → B x (lastQ x) ∧ r (lastQ x) = r x ∧
    ∀ y, B x y → r y = r x → B y (lastQ x)

theorem selfEnd (h : Below G w s p x y) : Below G w s p y y := by
  obtain ⟨_,_,_,_,m⟩ := h
  exact ⟨_,0,m,.nil,by rw [add_zero];exact m⟩

theorem strict (pos : Positive G w) (h : Below G w s p x y) (ne : x ≠ y) :
    (branch G w s p y).length < (branch G w s p x).length := by
  have no : x ∉ branch G w s p y := fun m => ne (antisymm pos h (member_branch.mp m))
  have nd := List.nodup_cons.mpr ⟨no,branch_nd⟩
  have sub : x :: branch G w s p y ⊆ branch G w s p x := by
    intro i m
    rcases List.mem_cons.mp m with rfl|u
    · exact member_branch.mpr h.self
    exact member_branch.mpr (h.trans (member_branch.mp u))
  exact nd.length_le_of_subset sub

theorem monoTier (h : Below G w s p x y) : tier G w s p y ≤ tier G w s p x := by
  have le : (branch G w s p y).length ≤ (branch G w s p x).length :=
    branch_nd.length_le_of_subset (fun _ m => member_branch.mpr (h.trans (member_branch.mp m)))
  have pos := List.length_pos_of_mem (member_branch.mpr (selfEnd h))
  exact Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt pos)).mpr (Nat.lt_of_le_of_lt le Nat.lt_log2_self))

theorem partition (pos : Positive G w) (s : Fin n) (p : Fin n → Fin n) :
    ∃ lastQ, Maximal G w s p lastQ := by
  classical
  let B := Below G w s p
  let r := tier G w s p
  have each : ∀ x, ∃ z, B x x → B x z ∧ r z = r x ∧ ∀ y, B x y → r y = r x → B y z := by
    intro x
    by_cases h : B x x
    · let P := fun z i => B x z ∧ r z = r x ∧ i = (branch G w s p z).length
      obtain ⟨z,_,_,⟨xz,hz,rfl⟩,le⟩ := minimum (List.finRange n) P
        (fun _ _ c a => ⟨c,a,fun _ b => Nat.le_of_eq (a.2.2.trans b.2.2.symm)⟩)
        ⟨x,List.mem_finRange _,_,h,rfl,rfl⟩
      refine ⟨z,fun _ => ⟨xz,hz,?_⟩⟩
      intro y xy hy
      rcases branches_meet xy xz hy hz (selfEnd xy) (selfEnd xz) with yz|zy
      · exact yz
      by_cases eq : z = y
      · exact eq ▸ selfEnd xz
      exact False.elim (Nat.not_le_of_gt (strict pos zy eq) (le y (List.mem_finRange _) _ ⟨xy,hy,rfl⟩))
    exact ⟨x,fun e => False.elim (h e)⟩
  exact ⟨fun x => Classical.choose (each x),fun x => Classical.choose_spec (each x)⟩

theorem label (pos : Positive G w) (h : Maximal G w s p lastQ)
    (xy : Below G w s p x y) : lastQ x = lastQ y ↔ tier G w s p x = tier G w s p y := by
  obtain ⟨_,ax,bx⟩ := h x xy.self
  obtain ⟨yy,ay,by'⟩ := h y (selfEnd xy)
  constructor
  · intro eq
    exact ax.symm.trans ((congrArg _ eq).trans ay)
  intro eq
  exact antisymm pos (by' _ (bx _ xy eq.symm) (ax.trans eq)) (bx _ (xy.trans yy) (ay.trans eq.symm))

theorem convex (pos : Positive G w) (h : Maximal G w s p lastQ)
    (xy : Below G w s p x y) (yz : Below G w s p y z)
    (eq : lastQ x = lastQ z) : lastQ x = lastQ y := by
  have e := (label pos h (xy.trans yz)).mp eq
  exact (label pos h xy).mpr (Nat.le_antisymm (e.symm ▸ monoTier yz) (monoTier xy))

theorem lemma13 (pos : Positive G w) (h : Maximal G w s p lastQ) :
    Intersections (Below G w s p) lastQ := by
  classical
  intro t
  have each : ∀ i : Fin (height n), ∃ z, ∀ x, Below G w s p x t →
      tier G w s p x = i.val → z = lastQ x := by
    intro i
    by_cases k : ∃ x, Below G w s p x t ∧ tier G w s p x = i.val
    · obtain ⟨x,a,b⟩ := k
      refine ⟨lastQ x,?_⟩
      intro y d e
      rcases a.compare d with xy|yx
      · exact (label pos h xy).mpr (b.trans e.symm)
      exact ((label pos h yx).mpr (e.trans b.symm)).symm
    exact ⟨s,fun x a b => False.elim (k ⟨x,a,b⟩)⟩
  refine ⟨(List.finRange (height n)).map (fun i => Classical.choose (each i)),by simp,?_⟩
  intro x a
  let i : Fin (height n) := ⟨_,tier_bound a⟩
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,Classical.choose_spec (each i) x a rfl⟩
end SubsetFT.Select
