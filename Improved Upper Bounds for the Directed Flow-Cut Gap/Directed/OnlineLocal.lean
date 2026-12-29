import Directed.OnlineChain
namespace Directed.Online
open Finset Adaptive Maker Fair
variable {X V : Type}

theorem build_nodes (w : X → ℚ) (x : X) (l : List X) :
    nodes (build w x l).2 ≤ 2*l.length+1 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [build,List.length_cons]
    split
    · rw [nodes]; omega
    rw [nodes,nodes]
    omega

theorem divide_nodes (a : ℚ) (l : List ℚ) : nodes (divide a l) = 2*l.length+1 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [divide,nodes,nodes,ih,List.length_cons]; omega

variable [Fintype V] [LinearOrder V]
theorem demand_nodes (P : Finset (Pair V)) (h : P.Nonempty) :
    nodes (demand P h) ≤ 2*Fintype.card V^2 + 1 := by
  unfold demand
  dsimp only
  refine (build_nodes ..).trans ?_
  rw [(sorted P).2.2]
  have := card_bound P
  omega

omit [LinearOrder V] in
theorem level_nodes (u f : V → ℚ) :
    nodes (sampler u f) ≤ 4*Fintype.card V+1 := by
  have h : (points u f).card ≤ 2*Fintype.card V :=
    (card_filter_le ..).trans ((card_union_le ..).trans
      ((add_le_add card_image_le card_image_le).trans_eq (by rw [card_univ,two_mul])))
  rw [sampler,divide_nodes,length_sort]
  omega
end Directed.Online
