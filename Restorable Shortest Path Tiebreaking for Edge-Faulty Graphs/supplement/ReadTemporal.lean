import ThreeSafety
namespace IndependentTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery CheckTemporal
variable {n c σ m m' D k t : Nat} {x : Fin n} {G G' : Graph (Fin n)} {P P' : Neighbors n}
    {S S' : Finset (Fin n)} {edge : Fin m → Arc (Fin n)} {edge' : Fin m' → Arc (Fin n)}

def Before (N : List (Fin n)) (x : Fin n) (A B : Lines n) (t : Nat) :=
  ∀ y ∈ N, ∀ i < t, (A y x)[i]? = (B y x)[i]?

def Signal (wire : Block) := decide (wire.getLast? = some (some [true]))

def Checks (P P' : Neighbors n) (x : Fin n) (a b : Notices n) (A B : Lines n)
    (c k : Nat) : Prop :=
  (∀ y z, (A y z).length = k ∧ (B y z).length = k ∧
    (∀ w, some w ∈ A y z → w.length ≤ (48+2*c)*n.log2) ∧
    (∀ w, some w ∈ B y z → w.length ≤ (48+2*c)*n.log2)) ∧
  (∀ t < k, Before (P x) x A B t → ∀ y, (A x y)[t]? = (B x y)[t]?) ∧
  (∀ y, (graphOf (accepted P a)).adj x y ↔
    y ∈ P x ∧ (Signal (A x y) = true ∨ Signal (A y x) = true)) ∧
  (Before (P x) x A B k → ∀ y, (graphOf (accepted P a)).adj x y ↔
    (graphOf (accepted P' b)).adj x y)

theorem getPrefix {A B : Lines n} {N : List (Fin n)} (h : Before N x A B t)
    (y : Fin n) (hy : y ∈ N) : (A y x).take t = (B y x).take t := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,List.getElem?_take]
  split
  · exact h y hy i ‹_›
  · rfl

theorem signal (pre : Block) (a : Notices n) (x y : Fin n) :
    Signal (pre ++ lastSlot a x y) = a x y := by
  unfold Signal lastSlot
  cases a x y <;> simp

theorem check {a b : Notices n} {A B : Lines n} (hp : Input G P) (hp' : Input G' P')
    (ha : ∀ u v, valid n c k (A u v)) (hb : ∀ u v, valid n c k (B u v))
    (final : ∀ u v, Signal (A u v) = a u v)
    (causal : Safe (P x) x A B (acknowledge P a x = acknowledge P' b x)) :
    Checks P P' x a b A B c k := by
  refine ⟨fun u v => ⟨(ha u v).1,(hb u v).1,(ha u v).2,(hb u v).2⟩,?_,?_,?_⟩
  · intro t _ h y
    have e := causal.send t (getPrefix h) y
    have z := congrArg (fun l : Block => l[t]?) e
    simpa only [List.getElem?_take_of_lt (Nat.lt_succ_self t)] using z
  · intro y
    rw [← accepted_known hp a,final,final]
    simp only [acknowledge,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  · intro h y
    have done := causal.done (fun v hv => by
      simpa only [List.take_of_length_le (ha v x).1.le,List.take_of_length_le (hb v x).1.le]
        using getPrefix h v hv)
    rw [← accepted_known hp a,← accepted_known hp' b,done]

theorem unused (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (a : Draws n m c) (y : Fin n) (hy : ¬(y ∈ P x ∧ x < y)) :
    distribute (ordered edge) a x y = ⟨0,Nat.pow_pos (by decide)⟩ := by
  have noneHere : (List.finRange m).find? (fun i => decide (ordered edge i = (x,y))) = none := by
    apply List.find?_eq_none.mpr
    intro i _ hit
    have eq := of_decide_eq_true hit
    obtain ⟨pres,inc⟩ := order_presentation h
    have ok : G.adj (ordered edge i).1 (ordered edge i).2 :=
      pres.valid (ordered edge i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have lt : (ordered edge i).1 < (ordered edge i).2 := inc i
    rw [eq] at ok lt
    exact hy ⟨(hp x y).mpr ok,lt⟩
  rw [distribute,noneHere]
  rfl

theorem owner (h : Presentation G (List.ofFn edge)) (h' : Presentation G' (List.ofFn edge'))
    (hp : Input G P) (hp' : Input G' P') (same : P x = P' x)
    {a : Draws n m c} {b : Draws n m' c}
    (hw : ∀ y ∈ P x, x < y → distribute (ordered edge) a x y = distribute (ordered edge') b x y) :
    distribute (ordered edge) a x = distribute (ordered edge') b x := by
  funext y
  by_cases hy : y ∈ P x ∧ x < y
  · exact hw y hy.1 hy.2
  · rw [unused h hp a y hy,unused h' hp' b y (by rwa [← same])]

theorem root_owned {d : Nat} {a b : Sample.Mask n d} (h : a x = b x) :
    x ∈ roots a ↔ x ∈ roots b := by
  unfold roots
  split <;> simp [h]

theorem physical₂ {z : Tape₂ n m c σ} {z' : Tape₂ n m' c σ}
    (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n)
    (h : Presentation G (List.ofFn edge)) (h' : Presentation G' (List.ofFn edge'))
    (hp : Input G P) (hp' : Input G' P') (same : P x = P' x)
    (ht : ∀ y ∈ P x, x < y → distribute (ordered edge) z.1 x y = distribute (ordered edge') z'.1 x y)
    (hsx : x ∈ S ↔ x ∈ S') (hr : z.2.1 x = z'.2.1 x)
    (hw : privateWord z.2.2 x = privateWord z'.2.2 x) (D : Nat) :
    let j := pipeline n σ D 2
    Checks P P' x (PortExecution.outputs₂ P edge c j S z)
      (PortExecution.outputs₂ P' edge' c j S' z')
      (all₂ P edge D S z) (all₂ P' edge' D S' z') c (total₂ n σ D c) :=
  check hp hp' (all₂_ok hn hs hsn P edge D S z) (all₂_ok hn hs hsn P' edge' D S' z')
    (fun u v => signal _ _ u v)
    (all₂_safe hn hs hsn D same (owner h h' hp hp' same ht) hsx (root_owned hr) hw)
#print axioms physical₂

theorem physical₃ {z : Tape₃ n m c σ} {z' : Tape₃ n m' c σ}
    (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n)
    (h : Presentation G (List.ofFn edge)) (h' : Presentation G' (List.ofFn edge'))
    (hp : Input G P) (hp' : Input G' P') (same : P x = P' x)
    (ht : ∀ y ∈ P x, x < y → distribute (ordered edge) z.1 x y = distribute (ordered edge') z'.1 x y)
    (hsx : x ∈ S ↔ x ∈ S') (hr : z.2.1 x = z'.2.1 x)
    (hq : z.2.2.1 x = z'.2.2.1 x)
    (hw : privateWord z.2.2.2 x = privateWord z'.2.2.2 x) (D : Nat) :
    let j := pipeline n σ D 8
    Checks P P' x (PortExecution.outputs₃ P edge c j S z)
      (PortExecution.outputs₃ P' edge' c j S' z')
      (all₃ P edge D S z) (all₃ P' edge' D S' z') c (total₃ n σ D c) :=
  check hp hp' (all₃_ok hn hs hsn P edge D S z) (all₃_ok hn hs hsn P' edge' D S' z')
    (fun u v => signal _ _ u v)
    (all₃_safe hn hs hsn D same (owner h h' hp hp' same ht) hsx (root_owned hr) (root_owned hq) hw)
#print axioms physical₃
end IndependentTemporal
