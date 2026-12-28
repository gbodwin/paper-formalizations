import Phases
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}

theorem decoded {a b : List Bits} (ha : PortMarks.bounded n c k a)
    (hb : PortMarks.bounded n c k b) (h : pad k a = pad k b) : a=b :=
  (padded ha).2.symm.trans ((congrArg (List.filterMap id) h).trans (padded hb).2)

def wave (P : Neighbors n) (σ : Nat) (A : State n) (a : Shift (addresses₁ n) q)
    (j : Nat) : Lines n :=
  fun y _ => pad σ (PortMarks.packets σ (PortMarks.run P σ A a j y))

def near (N : List (Fin n)) (x : Fin n) (U V : Mail n) :=
  U x = V x ∧ ∀ y ∈ N, U y = V y

theorem prepare_safe (limit : WireLimit n c bits q) (hp : P x=P' x) (ha : A x=A' x)
    (hw : privateWord a x=privateWord a' x) (σ H : Nat) :
    Safe (P x) x (preparation P A a bits σ H) (preparation P' A' a' bits σ H)
      (near (P x) x (PortMarks.base P A a bits σ H) (PortMarks.base P' A' a' bits σ H) ∧
       ∀ j, j ≤ H → ∀ z, PortMarks.delays P σ A a j z x = PortMarks.delays P' σ A' a' j z x) := by
  have hinit : Safe (P x) x (fun u v => pad σ (PortMarks.offer σ A a u v))
      (fun u v => pad σ (PortMarks.offer σ A' a' u v))
      (PortMarks.run P σ A a 0 x = PortMarks.run P' σ A' a' 0 x) := by
    refine fixed_out (fun y => congrArg (pad σ) (PortMarks.offer_local (σ:=σ) ha hw y)) ?_
    intro r
    apply PortMarks.initial_local hp ha hw
    intro y hy
    exact decoded (PortMarks.limits limit σ A a y x (fun _ => none)).1
      (PortMarks.limits limit σ A' a' y x (fun _ => none)).1 (r y hy)
  have st (h₀ : PortMarks.run P σ A a 0 x = PortMarks.run P' σ A' a' 0 x) (t)
      (prior : Prior (P x) x (wave P σ A a) (wave P' σ A' a') t) :
      PortMarks.run P σ A a t x = PortMarks.run P' σ A' a' t x := by
    induction t with
    | zero => exact h₀
    | succ t ih =>
      apply PortMarks.advance_local hp ha t
      intro y hy
      exact decoded (PortMarks.limits limit σ A a y x _).2
        (PortMarks.limits limit σ A' a' y x _).2 (prior t (by omega) y hy)
  have hnext := hinit.next (k:=σ) (fun _ _ => pad_length ..) (fun _ _ => pad_length ..)
    (fun h₀ => rounds_safe (F:=wave P σ A a) (G:=wave P' σ A' a') (k:=σ)
      (fun _ _ _ => pad_length ..) (fun _ _ _ => pad_length ..)
      (fun t prior y => by simp only [wave,st h₀ t prior]) H)
  have eq (P : Neighbors n) (A : State n) (a : Shift (addresses₁ n) q) :
      preparation P A a bits σ H =
        cat (cat (fun u v => pad σ (PortMarks.offer σ A a u v)) (rounds (wave P σ A a) H))
          (fun u _ => PortMarks.base P A a bits σ H u) := by
    unfold wave
    rw [← slots_rounds σ (fun t u => PortMarks.packets σ (PortMarks.run P σ A a t u))]
    rfl
  rw [eq,eq P' A' a']
  refine (hnext.next (k:=σ+H*σ)
    (Fixed.cat (fun _ _ => pad_length ..) (rounds_fixed (fun _ _ _ => pad_length ..) H))
    (Fixed.cat (fun _ _ => pad_length ..) (rounds_fixed (fun _ _ _ => pad_length ..) H))
    (q:=near (P x) x (PortMarks.base P A a bits σ H) (PortMarks.base P' A' a' bits σ H) ∧
      ∀ j, j ≤ H → ∀ z, PortMarks.delays P σ A a j z x = PortMarks.delays P' σ A' a' j z x)
    ?_).weaken And.right
  rintro ⟨h₀,hrecv⟩
  have msgs (s j) (hj : j ≤ H) :
      PortMarks.messages P σ A a s x j = PortMarks.messages P' σ A' a' s x j := by
    apply List.filterMap_congr
    intro t ht
    have lt := List.mem_range.mp ht
    exact congrFun (st h₀ t (fun r hr => hrecv r (by omega))) s
  have tab : PortMarks.table P σ A a H x = PortMarks.table P' σ A' a' H x := by
    funext s; simp only [PortMarks.table,ha,msgs s H le_rfl]
  have hb : PortMarks.base P A a bits σ H x = PortMarks.base P' A' a' bits σ H x := by
    simp only [PortMarks.base,tab]
  apply fixed_out (fun _ => hb)
  exact fun h => ⟨⟨hb,h⟩,fun j hj z => by funext i; simp only [PortMarks.delays, msgs _ j hj]⟩
#print axioms prepare_safe
end CheckTemporal
