import OnlineReachabilityPreservers.NineFanPanel

/-! Choose t disjoint sets of auxiliary paths at one marked occurrence.
Every choice of an entrance and a six-step return works, including across sets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

variable {P : Fin p} {B : Finset (Fin p)}

theorem collect (many : Rich rows i v (2*h)) (up : Upper rows i v h P)
    (low : Lower rows i v h P) (off : i ∉ B) (room : B.card+14*t ≤ h) :
    ∃ F : Fin t → Panel p, (∀ j, Good rows i v P (F j)) ∧
      (∀ j, Avoid B (F j).external) ∧ Pairwise (fun j k => List.Disjoint (F j).external (F k).external) := by
  induction t generalizing B with
  | zero => exact ⟨Fin.elim0,fun j => j.elim0,fun j => j.elim0,fun j => j.elim0⟩
  | succ t ih =>
    obtain ⟨g,good,miss⟩ := assemble many up low off (by omega)
    obtain ⟨clear,cap⟩ := enlarge off good.clean
    obtain ⟨f,one,safe,sep⟩ := ih clear (by have := good.size; omega)
    have apart (j : Fin t) : List.Disjoint g.external (f j).external := by
      intro a ha hb
      exact safe j a hb (mem_union_right _ (List.mem_toFinset.mpr ha))
    refine ⟨Fin.cons g f,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact good
      | succ j => simpa using one j
    · intro j
      cases j using Fin.cases with
      | zero => exact miss
      | succ j =>
        rw [Fin.cons_succ]
        exact fun a ha m => safe j a ha (mem_union_left _ m)
    intro j k ne
    cases j using Fin.cases <;> cases k using Fin.cases
    · exact (ne rfl).elim
    · simpa using apart _
    · simpa using (apart _).symm
    simpa using sep (fun e => ne (congrArg Fin.succ e))

def Grid (rows : Family n p) (i : Fin p) (v : Fin n) (t : ℕ) :=
  ∃ P, ∃ F : Fin t → Panel p, (∀ j, Good rows i v P (F j)) ∧
    Pairwise (fun j k => List.Disjoint (F j).external (F k).external) ∧
    ∀ j k, Through rows i v (F j).river (F j).front (F k).six

theorem front_mem {g : Panel p} {j : Fin p} (hit : j ∈ g.river::g.front) :
    j ∈ g.external := by
  unfold Panel.external
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hit))

theorem six_mem {g : Panel p} {j : Fin p} (hit : j ∈ g.six) : j ∈ g.external := by
  unfold Panel.external
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hit))

theorem grid (free : HalfBridgeFree (Before rows) 9) (many : Rich rows i v (2*(14*t))) :
    Grid rows i v t := by
  obtain ⟨P,up,low⟩ := threshold many
  obtain ⟨F,good,_,sep⟩ := collect (B:=∅) (t:=t) many up low (by simp) (by simp)
  refine ⟨P,F,good,sep,fun j k => splice free (good j).entry (good k).closing (good j).high ?_⟩
  rcases eq_or_ne j k with eq|ne
  · subst k
    have clean := (List.nodup_cons.mp (good j).clean).2
    unfold Panel.external at clean
    exact fun x a b => (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp clean).1).1).2.2 x a x b rfl
  exact fun _ a b => sep ne (front_mem a) (six_mem b)

end OnlineReachabilityPreservers.NineFan
