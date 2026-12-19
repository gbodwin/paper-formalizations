import OnlineReachabilityPreservers.WindowStripTest
import Mathlib.Data.Finset.Max

/-! The finite action detects every short graphically reduced word,
including words in which some consecutive levels commute. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
variable {n limit d : ℕ} {i j : Fin n}

/-- No occurrence of i can be moved to the front by commutations. -/
def Clear (i : Fin n) : Word n d → Prop
  | [] => True
  | a::l => Apart i a.1 ∨ (i ≠ a.1 ∧ ¬ Apart i a.1 ∧ Clear i l)

def Reduced : Word n d → Prop
  | [] => True
  | a::l => a.2 ≠ 0 ∧ Clear a.1 l ∧ Reduced l

def Fits (i : Fin n) (w : Test n limit) :=
  ∀ j ∈ w.val.head?, Apart i j

def Ready (i : Fin n) (x : State n limit d) (w : Test n limit) :=
  Fits i w ∧ x w ≠ 0 ∧ ∀ v : Test n limit, v.val.head? = some i →
    x v ≠ 0 → v.val.length ≤ w.val.length

private theorem longer {x : State n limit d} {w : Test n limit} (r : Ready i x w)
    (room : w.val.length < limit) (a : ZMod d) (nz : a ≠ 0) :
    ∃ v : Test n limit, v.val.head? = some i ∧ move i a x v ≠ 0 ∧
      w.val.length < v.val.length := by
  let v : Test n limit := ⟨i::w.val,room,List.isChain_cons.mpr ⟨r.1,w.property.2⟩⟩
  have old : x v = 0 := by
    by_contra e
    exact (Nat.lt_succ_self _).not_ge (r.2.2 v rfl e)
  have restEq : rest v = w := Subtype.ext rfl
  have hd : v.val.head? = some i := rfl
  exact ⟨v,hd,by simp [move,gate,hd,old,restEq,r.2.1,nz],Nat.lt_succ_self _⟩

private theorem largest {x : State n limit d} {w : Test n limit} (r : Ready i x w) :
    ∃ v, Ready i x v ∧ ∀ j, Apart i j → ∀ u : Test n limit,
      u.val.head? = some j → x u ≠ 0 → u.val.length ≤ v.val.length := by
  classical
  let _ := Fintype.ofFinite (Test n limit)
  let s := univ.filter (Ready i x)
  obtain ⟨v,hv,best⟩ := exists_max_image s (fun u => u.val.length)
    ⟨w,mem_filter.mpr ⟨mem_univ _,r⟩⟩
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  intro j gap u head hit
  by_cases high : w.val.length ≤ u.val.length
  · apply best
    refine mem_filter.mpr ⟨mem_univ _,?_,hit,fun t ht a => (r.2.2 t ht a).trans high⟩
    intro k hk
    have eq : k = j := Option.some.inj ((Option.mem_def.mp hk).symm.trans head)
    exact eq ▸ gap
  exact (le_of_not_ge high).trans (best _ (mem_filter.mpr ⟨mem_univ _,r⟩))

theorem ready [Nontrivial (ZMod d)] (l : Word n d) (short : l.length ≤ limit)
    (good : Reduced l) (free : Clear i l) : ∃ w, Ready i (read limit l seed) w := by
  induction l generalizing i with
  | nil =>
    refine ⟨⟨[],by simp⟩,by simp [Fits],by simp [seed],?_⟩
    intro v hd nz
    have ne : v.val ≠ [] := by intro e; simp [e] at hd
    simp [seed,ne] at nz
  | cons a l ih =>
    obtain ⟨nz,clear,red⟩ := (show a.2 ≠ 0 ∧ Clear a.1 l ∧ Reduced l from good)
    have len : l.length < limit := short
    rw [read_cons,Equiv.Perm.mul_apply,shift_apply]
    rcases (show Apart i a.1 ∨ i ≠ a.1 ∧ ¬ Apart i a.1 ∧ Clear i l from free) with gap|⟨ne,gap,cl⟩
    · obtain ⟨w,hit⟩ := ih len.le red clear
      obtain ⟨u,r,best⟩ := largest hit
      have room := lt_of_le_of_lt (le_of_not_gt fun h => r.2.1 (outside _ u h)) len
      obtain ⟨v,hd,act,more⟩ := longer r room a.2 nz
      refine ⟨v,?_,act,?_⟩
      · intro j hj
        rw [hd,Option.mem_def,Option.some.injEq] at hj
        exact hj ▸ gap
      intro t ht live
      have diff : i ≠ a.1 := by intro eq;exact self_close _ (eq ▸ gap)
      have old : read limit l seed t ≠ 0 := by simpa [move,gate,ht,diff] using live
      exact (best i gap.symm t ht old).trans more.le
    · obtain ⟨w,fit,hit,bound⟩ := ih len.le red cl
      have off : w.val.head? ≠ some a.1 := fun e => gap (fit _ (Option.mem_def.mpr e))
      refine ⟨w,fit,by simpa [move,gate,off] using hit,?_⟩
      intro v hd active
      exact bound v hd (by simpa [move,gate,hd,ne] using active)

theorem reduced_moves_seed [Nontrivial (ZMod d)] (l : Word n d) (short : l.length ≤ limit)
    (good : Reduced l) (ne : l ≠ []) : read limit l seed ≠ seed := by
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨nz,clear,red⟩ := (show a.2 ≠ 0 ∧ Clear a.1 l ∧ Reduced l from good)
    have len : l.length < limit := short
    obtain ⟨u,r⟩ := ready l len.le red clear
    have room := lt_of_le_of_lt (le_of_not_gt fun h => r.2.1 (outside _ u h)) len
    obtain ⟨v,_,act,more⟩ := longer r room a.2 nz
    intro eq
    have alive : read limit (a::l) seed v ≠ 0 := act
    have notnil : v.val ≠ [] := by intro e; simp [e] at more
    rw [eq] at alive
    simp [seed,notnil] at alive

theorem reduced_ne_one [Nontrivial (ZMod d)] (l : Word n d) (short : l.length ≤ limit)
    (good : Reduced l) (ne : l ≠ []) : read limit l ≠ 1 := by
  intro eq
  exact reduced_moves_seed l short good ne (by rw [eq];rfl)

end OnlineReachabilityPreservers.WindowStrip
