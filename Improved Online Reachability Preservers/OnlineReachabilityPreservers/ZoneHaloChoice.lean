import OnlineReachabilityPreservers.TerminalCutReserve
import OnlineReachabilityPreservers.WindowPairSelection
import OnlineReachabilityPreservers.HalfSixRowScores

/-! Two reservations per position. The first concerns a repeated competing path and the second a repeated direct path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

/-- An external triangle using the ordered pair y,x as the missing step. -/
def Arc (rows : Fin p → List (Fin n)) (P : Fin p) (x y : Fin n) (l : List (Fin p)) :=
  Before rows P y x ∧ ∃ R S t, l = [R,S] ∧ P ≠ R ∧ P ≠ S ∧ R ≠ S ∧
    ((Before rows R y t ∧ Before rows S x t ∧ R < S) ∨
      (Before rows R t y ∧ Before rows S t x ∧ P < R))

def Early (rows : Fin p → List (Fin n)) (P : Fin p) (x y : Fin n) (l : List (Fin p)) :=
  Before rows P y x ∧ ∃ A B C u v, l = [A,B,C] ∧
    P ∉ [A,B,C] ∧ [A,B,C].Nodup ∧
    Before rows A x u ∧ Before rows B u v ∧ Before rows C v y ∧ C < P

abbrev Test (n p : ℕ) := Fin p → Fin n → Fin n → List (Fin p) → Prop

def Saved (rows kept : Fin p → List (Fin n)) (F : Test n p) :=
  ∀ ⦃i x y l⦄, x ∈ kept i → F i x y l →
    ∃ z b, (rows i).idxOf y ≤ (rows i).idxOf z ∧ F i x z b ∧
      ∀ j ∈ b, kept j = []

private theorem pick (rows : Fin p → List (Fin n)) (F : Test n p) (d : ℕ)
    (size : ∀ ⦃i x y l⦄, F i x y l → i ∉ l ∧ l.length ≤ d) (i : Fin p) (x : Fin n) :
    ∃ b : List (Fin p), i ∉ b ∧ b.length ≤ d ∧
      ∀ y l, F i x y l → ∃ z, (rows i).idxOf y ≤ (rows i).idxOf z ∧ F i x z b := by
  classical
  let s := univ.filter (fun y => ∃ l, F i x y l)
  by_cases hs : s.Nonempty
  · obtain ⟨z,hz,top⟩ := exists_max_image s (rows i).idxOf hs
    obtain ⟨b,hb⟩ := (mem_filter.mp hz).2
    exact ⟨b,(size hb).1,(size hb).2,fun y l h =>
      ⟨z,top y (mem_filter.mpr ⟨mem_univ _,l,h⟩),hb⟩⟩
  exact ⟨[],by simp,by simp,fun y l h =>
    (hs ⟨y,mem_filter.mpr ⟨mem_univ _,l,h⟩⟩).elim⟩

theorem reserve (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 20 * ∑ i, (kept i).length ∧
      Saved rows kept (Arc rows) ∧ Saved rows kept (Early rows) := by
  have sizeA : ∀ ⦃i x y l⦄, Arc rows i x y l → i ∉ l ∧ l.length ≤ 2 := by
    rintro i x y l ⟨_,R,S,t,rfl,a,b,_⟩
    simp [a,b]
  have sizeB : ∀ ⦃i x y l⦄, Early rows i x y l → i ∉ l ∧ l.length ≤ 3 := by
    rintro i x y l ⟨_,A,B,C,u,v,rfl,off,_⟩
    exact ⟨off,by simp⟩
  choose a ao al aa using pick rows _ _ sizeA
  choose b bo bl bb using pick rows _ _ sizeB
  let bad (s : Fin p × Fin n) := (a s.1 s.2 ++ b s.1 s.2).toFinset
  obtain ⟨out,sub,pay,off⟩ := cut_incidence Prod.fst ss (by decide : 0 < 5) bad
    (fun ⟨i,x⟩ => by simp [bad,ao,bo])
    (fun ⟨i,x⟩ => (List.toFinset_card_le (a i x ++ b i x)).trans
      (by simp only [List.length_append];exact Nat.add_le_add (al i x) (bl i x)))
  refine ⟨out,sub,pay,?_,?_⟩
  · intro i x y l hx h
    obtain ⟨z,le,ok⟩ := aa i x y l h
    exact ⟨z,_,le,ok,fun j hj => List.eq_nil_iff_forall_not_mem.mpr fun u hu =>
      off i x hx j u hu (List.mem_toFinset.mpr (List.mem_append.mpr (.inl hj)))⟩
  intro i x y l hx h
  obtain ⟨z,le,ok⟩ := bb i x y l h
  exact ⟨z,_,le,ok,fun j hj => List.eq_nil_iff_forall_not_mem.mpr fun u hu =>
    off i x hx j u hu (List.mem_toFinset.mpr (List.mem_append.mpr (.inr hj)))⟩

end OnlineReachabilityPreservers.SevenRanks
