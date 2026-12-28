import RestorableShortestPaths.PreferredOverlay
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Charging long, converging path segments

Gupta–Khan, Theorem 12. Lists run backward from the destination, omitting
the destination itself. Convergence means the segment from any vertex to
its exit is determined by the vertex. There may be arbitrarily many lists,
with repetitions across lists. We count actual distinct near-exit vertices.
-/

namespace RestorableShortestPaths.Preferred

variable {V I : Type*} {ray : I → List V} {L : Nat}

def Converge (ray : I → List V) : Prop :=
  ∀ (i j : I) (u : Fin (ray i).length) (v : Fin (ray j).length),
    (ray i)[u] = (ray j)[v] → (ray i).take (u.val+1) = (ray j).take (v.val+1)

theorem same_depth (hc : Converge ray) {i j : I} {u : Fin (ray i).length} {v : Fin (ray j).length}
    (he : (ray i)[u] = (ray j)[v]) : u.val = v.val := by
  have h := congrArg List.length (hc i j u v he)
  simp only [List.length_take_of_le u.isLt,List.length_take_of_le v.isLt] at h
  omega

theorem same_nearer (hc : Converge ray) {i j : I} {u : Fin (ray i).length} {v : Fin (ray j).length}
    (he : (ray i)[u] = (ray j)[v]) (k : Nat) (hk : k ≤ u.val) :
    (ray i)[k]'(by omega) = (ray j)[k]'(by have := same_depth hc he;omega) := by
  have hh := congrArg (fun l => l[k]?) (hc i j u v he)
  have hl : k < ((ray i).take (u.val+1)).length := by rw [List.length_take_of_le u.isLt];omega
  have hr : k < ((ray j).take (v.val+1)).length := by rw [List.length_take_of_le v.isLt];have := same_depth hc he;omega
  simpa only [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr,List.getElem_take,Option.some.injEq] using hh

noncomputable def nearby [Fintype V] (ray : I → List V) (L : Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ i, ∃ u : Fin (ray i).length, u.val < L ∧ (ray i)[u] = x)

theorem nearby_packing [Fintype V] (hc : Converge ray) (hL : 0 < L)
    (long : ∀ i, L*L ≤ (ray i).length) :
    (nearby ray L).card*L ≤ Fintype.card V := by
  classical
  let N := nearby ray L
  have witness (x : N) : ∃ i, ∃ u : Fin (ray i).length, u.val < L ∧ (ray i)[u] = x.val :=
    (Finset.mem_filter.mp x.property).2
  choose idx depth hdepth atDepth using witness
  let rank (x : N) : Fin L := ⟨(depth x).val,hdepth x⟩
  let pos (x : N × Fin L) := finProdFinEquiv (rank x.1,x.2)
  let loc (x : N × Fin L) : Fin (ray (idx x.1)).length := (pos x).castLE (long _)
  let label (x : N × Fin L) := (ray (idx x.1))[loc x]
  have hil (x : N × Fin L) : (depth x.1).val ≤ (loc x).val := by
    change (depth x.1).val ≤ x.2.val + L*(depth x.1).val
    have h := Nat.mul_le_mul_right (depth x.1).val hL
    omega
  have inj : Function.Injective label := by
    intro x y equal
    have hp := same_depth hc equal
    have e : (rank x.1,x.2) = (rank y.1,y.2) := finProdFinEquiv.injective (Fin.ext hp)
    have ed := congrArg (fun a : Fin L × Fin L => a.1.val) e
    change (depth x.1).val = (depth y.1).val at ed
    have hprev := same_nearer hc equal (depth x.1).val (hil x)
    have ek : x.2=y.2 := congrArg (fun z : Fin L × Fin L => z.2) e
    apply Prod.ext _ ek
    apply Subtype.ext
    rw [← atDepth x.1,← atDepth y.1]
    change (ray (idx x.1))[(depth x.1).val] = (ray (idx y.1))[(depth y.1).val]
    exact hprev.trans (getElem_congr rfl ed _)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,N] using Fintype.card_le_of_injective label inj

end RestorableShortestPaths.Preferred

