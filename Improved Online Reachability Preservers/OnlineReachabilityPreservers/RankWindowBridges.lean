import OnlineReachabilityPreservers.RankWindowSteps

/-! A detour to the left across the main row must make many
unit returns. This rules out a half bridge into a terminal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows.Plan
variable {g : Plan} {i : g.I} {x y : g.V}

def height (g : Plan) (x : g.V) :=
  if x.val < g.N then x.val
  else if g.N+g.t ≤ x.val ∧ x.val < g.N+2*g.t then x.val-2*g.t
  else g.N

theorem moves (e : g.Step i x y) :
    g.height x ≤ g.height y + 1 ∧
    (i.val ≠ 4*g.t → g.height y < g.N → g.height y ≤ g.height x ∧ g.height x < g.N) := by
  rcases shape e with h|h|⟨j,_,h⟩ <;> unfold height N <;>
    unfold N at h <;> split_ifs <;> omega

variable {k : ℕ}

theorem walk (b : Bridge g.Step k) (a : Fin (k+2)) :
    g.height (b.vertex 0) ≤ g.height (b.vertex a) + a.val := by
  induction a using Fin.induction with
  | zero => simp
  | succ a ih =>
    have step := (moves (b.arcStep a)).1
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ]
    omega

theorem return_walk (b : Bridge g.Step k) (eq : b.river = g.main) (a : Fin (k+2))
    (inside : g.height (b.vertex a) < g.N) :
    g.height (b.vertex a) ≤ g.height (b.vertex 0) := by
  induction a using Fin.induction with
  | zero => exact le_rfl
  | succ a ih =>
    have ne : b.arc a ≠ g.main := fun h => b.river_ne_arc a (eq.trans h.symm)
    obtain ⟨le,lt⟩ := (moves (b.arcStep a)).2 (fun h => ne (Fin.ext h)) inside
    exact le.trans (ih lt)

set_option maxHeartbeats 800000 in
theorem free (g : Plan) : HalfBridgeFree g.Step 6 := by
  intro k bound b early
  change (b.arc (Fin.last k)).val < b.river.val at early
  have e := b.arcStep (Fin.last k)
  rw [Fin.succ_last] at e
  change g.Step (b.arc (Fin.last k)) (b.vertex (Fin.last k).castSucc) (b.vertex (Fin.last (k+1))) at e
  have z : g.Step (b.arc 0) (b.vertex (0 : Fin (k+1)).castSucc) (b.vertex (0 : Fin (k+1)).succ) := b.arcStep 0
  rw [Fin.castSucc_zero] at z
  have ne : b.river.val ≠ (b.arc 0).val := fun h => b.river_ne_arc 0 (Fin.ext h)
  have mainVal : g.main.val = 4*g.t := rfl
  rcases shape b.riverStep with ⟨main,lt,on⟩|pad|⟨j,far,h⟩
  · have f : g.height (b.vertex (Fin.last (k+1))) = (b.vertex (Fin.last (k+1))).val :=
      ite_eq_left on
    have a := return_walk b (Fin.ext main) (Fin.last (k+1)) (f ▸ on)
    rw [f,show g.height (b.vertex 0) = (b.vertex 0).val from ite_eq_left (lt.trans on)] at a
    exact lt.not_ge a
  · rcases shape e with h|h|⟨j,_,h⟩ <;> unfold N at pad h <;> omega
  rcases h with h|h|h|h
  · rcases shape e with f|f|⟨l,_,f⟩ <;> unfold N at h f <;> omega
  · rcases shape e with f|f|⟨l,_,f⟩ <;> unfold N at h f <;> try omega
    obtain ⟨lab,start,finish⟩ := h
    rcases f with f|f|f|f <;> try omega
    have jl : j = l := by omega
    subst l
    have s := walk b (Fin.last k).castSucc
    rw [Fin.val_castSucc,Fin.val_last] at s
    have u : (b.vertex 0).val < g.N := by unfold N;omega
    have v : (b.vertex (Fin.last k).castSucc).val < g.N := by unfold N;omega
    unfold height at s
    rw [ite_eq_left u,ite_eq_left v] at s
    omega
  · rcases shape e with f|f|⟨l,_,f⟩ <;> unfold N at h f <;> omega
  · rcases shape z with f|f|⟨l,_,f⟩ <;> unfold N at h f <;> omega

end OnlineReachabilityPreservers.RankWindows.Plan
