import SubsetFT.SmallSide
namespace SubsetFT.Suffix
open Std Scale Select Review Rect Uniform
variable {n a : Nat} {G : Rel n} {S T : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {dir : Bool}

def oriented (G : Rel n) (w : Cost n A) (S T R : Hit.V n) (L : Nat) : Rel n :=
  if S.length ≤ T.length then Union G w S T R L
  else rev (Union (rev G) (rev w) T S R L)

def Works (G : Rel n) (w : Cost n A) (S T : Hit.V n) (J : Rel n)
    (dir : Bool) (a : Nat) :=
  Sub J G ∧ Sub (Used G w S T) J ∧
    ∃ D : Edges n, (∀ i j, (i,j) ∈ D ↔ J i j) ∧
      D.length^3 ≤ Suffix.cap dir n a (S.length*T.length)

/-- The one-sided sampling argument, including both size terms. -/
theorem forward (pos : Positive G w) (mode : Regime dir G w)
    (pr : projects G (unit n) w) (un : Unique G w)
    (ndS : S.Nodup) (ndT : T.Nodup) (hp : 0 < S.length*T.length) (small : S.length ≤ T.length)
    (a : Nat) :
    let L := cutoff n (S.length*T.length) n
    Likely n (sampleSize n a L) (n^a) (fun R => Works G w S T (Union G w S T R L) dir a) := by
  intro L
  have sl := ndS.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  have tl := ndT.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl tl
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pos_of_mul_pos_left hp) tl
  obtain ⟨hl,le,h,low⟩ := rounded hp (Nat.mul_le_mul sl tl)
  obtain ⟨P,simple,num,all⟩ := table pos un
  apply (simultaneous (a:=a) (positiveRef pos) hn (Nat.min_le_left _ _) P simple num hl
    (fit hl)).imp
  intro R e ok
  obtain ⟨D,len,cover⟩ := count pos mode pr un S T R L
  refine ⟨sub,inclusion pos pr un ?_,D,cover,
    Nat.le_trans (Nat.pow_le_pow_left len 3) (size dir hl le h low small (mem.mp e).2)⟩
  intro s t f l p q hq
  have eq : q = s::l := by simpa using hq
  exact ok.1 q (eq.symm ▸ all s t f l p)

theorem turnBack {J : Rel n} (h : Works (rev G) (rev w) T S J dir a) :
    Works G w S T (rev J) dir a := by
  obtain ⟨z,u,D,c,k⟩ := h
  refine ⟨fun _ _ e => z e,fun _ _ e => u (flipUsed e),D.map Prod.swap,?_,?_⟩
  · intro i j
    simp [rev,c]
    constructor
    · rintro ⟨u,v,g,rfl,rfl⟩;exact g
    exact fun g => ⟨_,_,g,rfl,rfl⟩
  rw [List.length_map,Nat.mul_comm S.length];exact k

theorem orientedSample (pos : Positive G w) (mode : Regime dir G w)
    (pr : projects G (unit n) w) (un : Unique G w)
    (ndS : S.Nodup) (ndT : T.Nodup) (hp : 0 < S.length*T.length) (a : Nat) :
    let L := cutoff n (S.length*T.length) n
    Likely n (sampleSize n a L) (n^a) (fun R => Works G w S T (oriented G w S T R L) dir a) := by
  by_cases small : S.length ≤ T.length
  · simp only [oriented,small,ite_true]
    exact forward pos mode pr un ndS ndT hp small a
  have positive : Positive (rev G) (rev w) := fun _ _ h => pos h
  rw [Nat.mul_comm S.length] at hp
  have h := forward positive (flipRegime mode) (flipProject pr) (flipUnique un) ndT ndS hp
    (by omega) a
  simp only [oriented,small,ite_false,Nat.mul_comm S.length T.length]
  exact h.imp (fun _ _ k => turnBack k)

omit [Scale A] in
theorem covered {J : Rel n} (h : Works G w S T J dir a) :
    ∃ D, Covers dir (Chosen dir G w S T) D ∧
      D.length^3 ≤ Suffix.cap dir n a (S.length*T.length) := by
  obtain ⟨_,u,D,e,l⟩ := h
  refine ⟨D,?_,l⟩
  rintro i j (p|⟨hd,p⟩)
  · exact .inl ((e _ _).mpr (u p))
  exact .inr ⟨hd,(e _ _).mpr (u p)⟩
end SubsetFT.Suffix
