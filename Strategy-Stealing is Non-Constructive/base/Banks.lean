import Storage
namespace Steal.Storage
open Code Code.Tapes Compute
variable {I J : Type}

def packOps (u : I → List Nat) (v : J → List Nat) : Op I J → List Nat
| .bit b => [2,bit b]
| .input i => 4 :: u i
| .gate j => 3 :: v j
| .inv => [10]
| .bin c => [if c then 0 else 1]

theorem postBits (u : I → List Nat) (v : J → List Nat) (e : Expr I J) :
    (stream ((post e).flatMap (packOps u v))).length =
    (stream (encodeExpr u v e)).length := by
  induction e with
  | lit | inp | reg => simp [post,packOps,encodeExpr]
  | neg e ih =>
    simp only [post,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      packOps,List.append_nil,stream_append,List.length_append,ih,encodeExpr,
      stream_cons,List.length_cons,show stream [] = [] from rfl,List.length_nil]
    omega
  | both e f ih jh | either e f ih jh =>
    simp only [post,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      packOps,List.append_nil,stream_append,List.length_append,ih,jh,encodeExpr,
      stream_cons,List.length_cons,↓reduceIte,Bool.false_eq_true]
    simp [stream]
    <;> omega

def bytes (u : I → List Nat) (v : J → List Nat) (L : Layer I J) :=
  L.flatMap fun (j,e) => 5 :: (v j ++ encodeExpr u v e)
def layerBytes (u : I → List Nat) (v : J → List Nat) (L : Layer I J) :=
  6 :: (bytes u v L ++ [7])
def regCost (v : J → List Nat) (j : J) := (stream (v j)).length

theorem pairWidth (q : Identical) :
    (stream (encodeCircuit q.u q.v q.C)).length ≤ len SMMMove q := by
  change _ ≤ (stream (encodePair q.u q.v q.xs q.C)).length
  simp only [encodePair,stream_append,List.length_append]
  omega

theorem layerWidth (q : Identical) (L : Layer q.I q.J) (m : L ∈ q.C.layers) :
    (stream (bytes q.u q.v L)).length ≤ len SMMMove q := by
  have h (Ls : List (Layer q.I q.J)) (mem : L ∈ Ls) :
      (stream (bytes q.u q.v L)).length ≤
      (stream (Ls.flatMap (layerBytes q.u q.v))).length := by
    induction Ls with
    | nil => contradiction
    | cons l ls ih =>
      rw [List.flatMap_cons,stream_append,List.length_append]
      rcases List.mem_cons.mp mem with rfl|a
      · rw [layerBytes,stream_cons,List.length_append,List.length_cons,stream_append,
          List.length_append]
        omega
      · have := ih a; omega
  apply Nat.le_trans _ (pairWidth q)
  change _ ≤ (stream (q.C.layers.flatMap (layerBytes q.u q.v) ++ _)).length
  rw [stream_append,List.length_append]
  exact Nat.le_trans (h _ m) (Nat.le_add_right _ _)

theorem gateWidth (q : Identical) (e : Expr q.I q.J)
    (m : e = q.C.out ∨ ∃ L ∈ q.C.layers, ∃ j, (j,e) ∈ L) :
    (stream ((post e).flatMap (packOps q.u q.v))).length ≤ len SMMMove q := by
  rw [postBits]
  rcases m with rfl|⟨L,m,j,k⟩
  · apply Nat.le_trans _ (pairWidth q)
    rw [encodeCircuit,stream_append,List.length_append,stream_cons,List.length_append,
      List.length_cons]
    omega
  apply Nat.le_trans _ (layerWidth q L m)
  clear m
  unfold bytes
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [List.flatMap_cons,stream_append,List.length_append]
    rcases List.mem_cons.mp k with rfl|a
    · rw [stream_cons,List.length_append,List.length_cons,stream_append,List.length_append]
      omega
    · exact Nat.le_trans (ih a) (Nat.le_add_left _ _)

theorem updateWidth (q : Identical) (A : List q.I) (R : List q.J) (L : Layer q.I q.J) :
    items (regCost q.v) (update A R L) ≤ (stream (bytes q.u q.v L)).length := by
  unfold update bytes items
  induction L with
  | nil => simp
  | cons x L ih =>
    rcases x with ⟨j,e⟩
    rw [List.filterMap_cons,List.flatMap_cons,stream_append,List.length_append]
    simp only [stream_cons,List.length_append,List.length_cons,stream_append] at *
    by_cases b : eval A R e = true
    · simp only [b,↓reduceIte,List.map_cons,List.sum_cons,regCost] at *
      omega
    · simp only [b,Bool.false_eq_true,↓reduceIte]; omega

theorem bankWidth (q : Identical) (A : List q.I) (L R : List (Layer q.I q.J))
    (e : q.C.layers = L ++ R) :
    items (regCost q.v) (L.foldl (update A) []) ≤ len SMMMove q := by
  have h (Ls : List (Layer q.I q.J)) (m : ∀ x ∈ Ls, x ∈ q.C.layers)
      (r : List q.J) (w : items (regCost q.v) r ≤ len SMMMove q) :
      items (regCost q.v) (Ls.foldl (update A) r) ≤ len SMMMove q := by
    induction Ls generalizing r with
    | nil => exact w
    | cons l ls ih =>
      refine ih (fun x a => m x (by simp [a])) _
        (Nat.le_trans (updateWidth q A r l) (layerWidth q l (m _ (by simp))))
  exact h L (fun x m => by rw [e]; simp [m]) [] (by simp [items])
end Steal.Storage
