import OnlineReachabilityPreservers.CedarPrime

/-! Layered paths translated by group elements. Three displacement tests suffice through cutoff four. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {A G : Type*} [AddCommGroup G] {L : ℕ}

def step (F : A → Fin L → G) (a : A) (i j : Fin L) := F a j - F a i

structure Tests (F : A → Fin L → G) : Prop where
  one : ∀ ⦃a b i j⦄, i < j → a ≠ b → step F a i j ≠ step F b i j
  two : ∀ ⦃a b c i j k⦄, i < j → j < k → a ≠ b → b ≠ c → a ≠ c →
    step F a i j + step F b j k ≠ step F c i k
  three : ∀ ⦃a b c d i j k l⦄, i < j → j < k → k < l → a ≠ b → b ≠ c → c ≠ d → a ≠ d →
    step F a i j + step F b j k + step F c k l ≠ step F d i l

def walk (F : A → Fin L → G) (r : A × G) :=
  List.ofFn fun i => (i,r.2 + F r.1 i)

variable {F : A → Fin L → G} {r s : A × G} {v w : Fin L × G}

theorem simple (F : A → Fin L → G) (r : A × G) : (walk F r).Nodup :=
  List.nodup_ofFn.mpr fun _ _ eq => congrArg Prod.fst eq

theorem member : v ∈ walk F r ↔ r.2 + F r.1 v.1 = v.2 := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    rfl
  · exact fun eq => ⟨v.1,Prod.ext rfl eq⟩

theorem apart (ne : r ≠ s) (a : v ∈ walk F r) (b : v ∈ walk F s) : r.1 ≠ s.1 := by
  intro eq
  apply ne
  refine Prod.ext eq (add_right_cancel (b := F s.1 v.1) ?_)
  rw [← eq,member.mp a,eq,member.mp b]

variable [DecidableEq (Fin L × G)]
local instance (priority := high) : BEq (Fin L × G) := instBEqOfDecidableEq

theorem position (on : v ∈ walk F r) : (walk F r).idxOf v = v.1.val := by
  have bound : v.1.val < (walk F r).length := by simp [walk]
  have atV : (walk F r)[v.1.val] = v := by
    simp only [walk,List.getElem_ofFn,Fin.eta,member.mp on,Prod.mk.eta]
  have h := (simple F r).idxOf_getElem _ bound
  rw [atV] at h
  exact h

theorem travel (h : Before (walk F) r v w) :
    v.1 < w.1 ∧ step F r.1 v.1 w.1 = w.2-v.2 := by
  refine ⟨?_,?_⟩
  · have := h.2.2
    exact (position h.1).symm.trans_lt (this.trans_eq (position h.2.1))
  rw [step,← member.mp h.1,← member.mp h.2.1,add_sub_add_left_eq_sub]

theorem legal (test : Tests F) : BridgeFree (Before (walk F)) 4 := by
  intro m hm
  refine ⟨fun b => ?_⟩
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · have x := b.arcStep 0
    have r := b.riverStep
    exact test.one (travel x).1 (apart (b.river_ne_arc 0).symm x.1 r.1)
      ((travel x).2.trans (travel r).2.symm)
  · have x := b.arcStep 0
    have y := b.arcStep 1
    have r := b.riverStep
    apply test.two (travel x).1 (travel y).1
      (apart (b.distinctArcs.ne (by decide : (0:Fin 2) ≠ 1)) x.2.1 y.1)
      (apart (b.river_ne_arc 1).symm y.2.1 r.2.1) (apart (b.river_ne_arc 0).symm x.1 r.1)
    exact (congrArg₂ (· + ·) (travel x).2 (travel y).2).trans
      ((show (b.vertex 1).2-(b.vertex 0).2+((b.vertex 2).2-(b.vertex 1).2) =
        (b.vertex 2).2-(b.vertex 0).2 by abel).trans (travel r).2.symm)
  have x := b.arcStep 0
  have y := b.arcStep 1
  have z := b.arcStep 2
  have r := b.riverStep
  apply test.three (travel x).1 (travel y).1 (travel z).1
    (apart (b.distinctArcs.ne (by decide : (0:Fin 3) ≠ 1)) x.2.1 y.1)
    (apart (b.distinctArcs.ne (by decide : (1:Fin 3) ≠ 2)) y.2.1 z.1)
    (apart (b.river_ne_arc 2).symm z.2.1 r.2.1) (apart (b.river_ne_arc 0).symm x.1 r.1)
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (travel x).2 (travel y).2) (travel z).2).trans
    ((show (b.vertex 1).2-(b.vertex 0).2+((b.vertex 2).2-(b.vertex 1).2)+
      ((b.vertex 3).2-(b.vertex 2).2) = (b.vertex 3).2-(b.vertex 0).2 by abel).trans (travel r).2.symm)

end OnlineReachabilityPreservers.Cedar
