import RestorableShortestPaths.ExternalNames
import Schedule
import RestorableShortestPaths.CoreSpannerTime
namespace CheckSpannerBudget
open RestorableShortestPaths Distributed Local Discovery Truncated Blocks Preorder DeliveryBudget
open RestorableShortestPaths.Distributed.Additive RestorableShortestPaths.Distributed.Sample
variable {n m c w σ D i f b k t M : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {ids : Fin n → Nat} {o : Fin n}

def signals (P : Neighbors n) (C : Finset (Fin n)) (f : Nat) (x : Fin n) : Block :=
  [some [bit C x],some [short (P x) (bit C) f]]

theorem signals_ok (hn : 2 ≤ n) (c : Nat) (C : Finset (Fin n)) (x : Fin n) :
    valid n c 2 (signals P C f x) := by
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  have ha : 1 ≤ allowance n c := Nat.mul_pos (by omega) hl
  refine ⟨rfl,?_⟩
  intro v hv
  simp only [signals,List.mem_cons,List.not_mem_nil,or_false,Option.some.injEq] at hv
  rcases hv with rfl|rfl <;> exact ha

theorem signals_local {C C' : Finset (Fin n)} {P' : Neighbors n} {x : Fin n}
    (own : bit C x = bit C' x) (ports : P x = P' x)
    (earlier : ∀ y ∈ P x, bit C y = bit C' y) : signals P C f x = signals P' C' f x := by
  rw [signals,signals,own,(attach_local (f := f) (P x) earlier).1,ports]

theorem time (hn : 2 ≤ n) (hd : 0 < D) (he : Elected G P ids D w i o)
    (hb : 0 < b) (h : Time n (quota n b c) (2*2^i) (c+2) b t k M) :
    Runtime n b D (factor b c (k*(roundsLog n (c+2))^t))
      (expense i+postElection (2^i)+(2+M)) := by
  obtain ⟨z,hz,hv⟩ := h
  have bound := duration hn hb hv
  have := he.rounds
  have := he.size
  apply runtime_of_cost hn
  unfold postElection
  omega

theorem both (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D)
    (he : Elected G P ids D w i o) (e : Fin n ≃ Fin n)
    (edge : Fin m → Arc (Fin n)) (h : Presentation (rename G e) (List.ofFn edge))
    (hp : Input G P) (c : Nat) :
    let T := neighborImage P e
    let d := 2*2^i
    Spanned₂ (rename G e) T edge d c (PortExecution.outputs₂ T edge (c+2)) ∧
    Spanned₃ (rename G e) T edge d c (PortExecution.outputs₃ T edge (c+2)) ∧
    (∀ (z : Coin n 2 × Random₂ n m c) x y,
      let C := centers z.1
      let xs := signals T C 2 x ++ all₂ T edge d C z.2 x y
      Runtime n 2 D (speed₂ n c) (expense i + postElection (2^i) + xs.length) ∧
      ∀ v, some v ∈ xs → v.length ≤ allowance n (c+2)) ∧
    (∀ (z : Coin n 8 × Random₃ n m c) x y,
      let C := centers z.1
      let xs := signals T C 3 x ++ all₃ T edge d C z.2 x y
      Runtime n 8 D (speed₃ n c) (expense i + postElection (2^i) + xs.length) ∧
      ∀ v, some v ∈ xs → v.length ≤ allowance n (c+2)) := by
  obtain ⟨a,b⟩ := PortExecution.spanner h (input_rename hp e) hn (diameter_rename hc he.bound e) c
  have hD := diameter_positive hc hd hn
  refine ⟨a,b,?_,?_⟩
  · intro z x y
    obtain ⟨h₁,h₂,_⟩ := quota_bound hn 2 c
    have h₃ := join (signals_ok (P := neighborImage P e) (f := 2) hn (c+2) (centers z.1) x)
      (all₂_ok hn h₁ h₂ (neighborImage P e) edge (2*2^i) (centers z.1) z.2 x y)
    refine ⟨?_,h₃.2⟩
    rw [h₃.1]
    exact time hn hD he (by decide : 0 < 2) (time₂ h₁ h₂ (2*2^i) (c+2))
  · intro z x y
    obtain ⟨h₁,h₂,_⟩ := quota_bound hn 8 c
    have h₃ := join (signals_ok (P := neighborImage P e) (f := 3) hn (c+2) (centers z.1) x)
      (all₃_ok hn h₁ h₂ (neighborImage P e) edge (2*2^i) (centers z.1) z.2 x y)
    refine ⟨?_,h₃.2⟩
    rw [h₃.1]
    exact time hn hD he (by decide : 0 < 8) (time₃ h₁ h₂ (2*2^i) (c+2))

#print axioms signals_local
#print axioms both
end CheckSpannerBudget
