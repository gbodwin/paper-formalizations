import OnlineReachabilityPreservers.ShoreRange

/-! A transitive triangle cannot span less than either reserved return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i j a : Fin p} {x y z w v : Fin n}

theorem Spare.trail (s : Spare src rows i v w) (one : Unique src)
    (edge : Before src j v z ∨ Before src j w z) (on : z ∈ rows j) (ne : w ≠ z) :
    Trail src rows rows z v w [0] 2 := by
  obtain ⟨b,c,u,⟨bc,_,_,vu,uw⟩,gone,dead⟩ := s
  have uz : u ≠ z := by
    intro eq
    subst u
    rcases edge with e | e
    · have bj : b ≠ j := fun same => by subst b; simp [gone] at on
      exact listBefore_ne vu (one bj vu.1 e.1 vu.2.1 e.2.1)
    have cj : c ≠ j := fun same => by subst c; simp [dead] at on
    exact listBefore_ne uw (one cj uw.1 e.2.1 uw.2.1 e.1)
  intro _
  refine ⟨[b,c],.cons ⟨vu,uz⟩ (.cons ⟨uw,ne⟩ (.nil _)),by simp [bc],le_rfl,?_⟩
  intro k m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> simp [code,gone,dead]

theorem local_trail (step : Before src i v w) (on : x ∈ rows i) (ne : w ≠ z) :
    Trail src rows rows z v w [i.val+2] 1 := by
  intro _
  exact ⟨[i],.cons ⟨step,ne⟩ (.nil _),by simp,le_rfl,by simp [active (mid:=rows) on]⟩

theorem distances (base : Support src rows 6) (one : Unique src)
    (e : Triangle rows i j a x y z) {l r l' r' : ℕ}

    (source : Backups src rows W i x l r) (target : Backups src rows W i y l' r') :
    block src W i x + 2^l' ≤ block src W i y ∧ block src W i x + 2^r ≤ block src W i y := by
  have xy := base.lift e.first
  have xz := base.lift e.direct
  have yz := base.lift e.last
  have away (u) (h : u ∈ src i) : u ≠ z := by
    intro eq
    subst u
    exact listBefore_ne yz (one e.ij xy.2.1 yz.1 h yz.2.1)
  have order := prior base e
  have a1 := e.ij
  have a2 := e.ai
  have a3 := e.aj
  have left : block src W i x + 2^l' ≤ block src W i y := by
    by_contra! bad
    obtain ⟨w,on,lt,s⟩ := target.left
    have wx : Before src i w x := ⟨on,xy.1,lt_of_not_ge fun le =>
      (show block src W i w < block src W i x by omega).not_ge (Nat.div_le_div_right le)⟩
    have t := (s.trail one (.inl yz) e.last.2.1 (away w on)).join
      (local_trail wx e.first.1 (listBefore_ne xz))
    exact clash t base e.direct e.last order (by decide) (by simp [Fin.val_inj]; grind only)
  refine ⟨left,?_⟩
  · rcases source.right with zero | ⟨v,on,lt,s⟩
    · rw [zero,pow_zero]; have := Nat.two_pow_pos l'; omega
    by_contra! bad
    have yv : Before src i y v := ⟨xy.2.1,on,lt_of_not_ge fun le =>
      (show block src W i y < block src W i v by omega).not_ge (Nat.div_le_div_right le)⟩
    have t := (local_trail yv e.first.1 (away v on)).join
      (s.trail one (.inr xz) e.direct.2.1 (listBefore_ne xz))
    exact clash t base e.direct e.last order (by decide) (by simp [Fin.val_inj]; grind only)

end OnlineReachabilityPreservers.Shore
