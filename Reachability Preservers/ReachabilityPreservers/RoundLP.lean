import ReachabilityPreservers.IntegralFlow
import ReachabilityPreservers.FlowCuts
import ReachabilityPreservers.ShortRoutes

namespace ReachabilityPreservers.Rounding
open Finset Density
variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
  {G P H Q : Graph V} {x : LP V} {d k c F : ℕ}

def draws (G : Graph V) (x : LP V) (k c : ℕ) :=
  let n := Fintype.card V
  blocks (n^2) x G * repeats n k c

def alphabetSize (G : Graph V) (x : LP V) :=
  let B := Fintype.card V ^ 2
  (alphabet B x G (pad B x G)).card

def space (G : Graph V) (x : LP V) (k c : ℕ) : Finset (Fin (draws G x k c) → Thin.Ticket V) :=
  let n := Fintype.card V
  tapes (n^2) x G (repeats n k c)

def execute (G Q : Graph V) (x : LP V) (d k c : ℕ)
    (y : Fin (draws G x k c) → Thin.Ticket V) :=
  backbone G Q x d k ∪ Thin.draw y

def rate (n c : ℕ) := (6*(c+3)+24)*bits n

def within (G Q : Graph V) (x : LP V) (k F : ℕ) (A : Graph V) :=
  A ⊆ G ∧ x.heavy Q ⊆ served Q A ∧
    A.card*x.scale ≤ F*k*max (x.cost G) (terminals Q*x.scale)

omit [LinearOrder V] in
theorem resources (G : Graph V) (x : LP V) (k c : ℕ) :
    let n := Fintype.card V
    0 < (space G x k c).card ∧
    (space G x k c).card = (alphabetSize G x)^(draws G x k c) ∧
    alphabetSize G x ≤ (4*n^2+2)*n^2 ∧
    draws G x k c ≤ (4*n^2+2)*(k+(c+2)*bits n) := by
  let B := Fintype.card V ^ 2
  have b : 0 < B := pow_pos Fintype.card_pos _
  obtain ⟨l,u⟩ := peak b (Thin.cap G) x
  refine ⟨?_,Thin.rows_card _ _,u,Nat.mul_le_mul_right _ l⟩
  change 0 < (Thin.rows (draws G x k c) (alphabet B x G (pad B x G))).card
  rw [Thin.rows_card,width,pad_eq b]
  exact pow_pos (Nat.mul_pos (Nat.succ_pos _) b) _

omit [Fintype V] [Nonempty V] in
theorem scale_le (ne : Q.Nonempty) (x : LP V) :
    x.scale ≤ max (x.cost G) (terminals Q*x.scale) := by
  have l : 0 < (Q.image Prod.fst).card := card_pos.mpr (ne.image Prod.fst)
  exact (Nat.le_mul_of_pos_left x.scale (l.trans_le (le_max_left _ _))).trans (le_max_right _ _)

theorem direct_cost (ne : Q.Nonempty) (hk : 0 < k) (x : LP V) (c : ℕ) :
    let n := Fintype.card V
    draws G x k c*x.scale ≤ 6*(c+3)*bits n*k*max (x.cost G) (terminals Q*x.scale) := by
  let n := Fintype.card V
  let W := max (x.cost G) (terminals Q*x.scale)
  have b : blocks (n^2) x G*x.scale ≤ 6*W := by
    apply (fee (pow_pos Fintype.card_pos _) (Thin.cap G) x).trans
    have := scale_le (G := G) ne x
    have : x.cost G ≤ W := le_max_left _ _
    unfold W at *
    omega
  unfold draws
  calc
    _ = blocks (n^2) x G*x.scale*repeats n k c := by ring
    _ ≤ _ := Nat.mul_le_mul b (repeats_le (n := n) hk c)
    _ = _ := by unfold W n; ring

theorem correct (ok : x.Feasible G Q d) (ne : Q.Nonempty) (hk : 0 < k)
    (bal : Fintype.card V*d ≤ 2*k^2)
    {y : Fin (draws G x k c) → Thin.Ticket V} (m : y ∈ space G x k c)
    (success : ¬bad Q x d k (Thin.draw y)) :
    within G Q x k (rate (Fintype.card V) c) (execute G Q x d k c y) := by
  let n := Fintype.card V
  let W := max (x.cost G) (terminals Q*x.scale)
  obtain ⟨u,a,b⟩ := backbone_spec ok hk bal
  refine ⟨union_subset u (subset m),?_,?_⟩
  · intro p hp
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp hp).1,(Search.from_spec _ _ _).mpr ?_⟩
    rcases lt_or_ge (support x d p).card k with h|h
    · have z : p.2 ∈ Search.fromNode (Thin.draw y) p.1 :=
        by_contra fun t => success ⟨p,hp,h,t⟩
      exact liftReach subset_union_right ((Search.from_spec _ _ _).mp z)
    have z := a (mem_filter.mpr ⟨hp,h⟩)
    exact liftReach subset_union_left ((Search.from_spec _ _ _).mp (mem_filter.mp z).2)
  · apply le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
      (Nat.add_le_add b (Thin.draw_card y))))
    rw [add_mul,mul_assoc (24*bits n*k)]
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (show terminals Q*x.scale ≤ W from le_max_right _ _))
      (direct_cost ne hk x c (G := G))).trans
    exact le_of_eq (by unfold W n rate; ring)

def law (G Q : Graph V) (x : LP V) (d k c : ℕ) :=
  (space G x k c).val.map (execute G Q x d k c)

open scoped Classical in
theorem guarantee (ok : x.Feasible G Q d) (ne : Q.Nonempty) (hk : 0 < k)
    (bal : Fintype.card V*d ≤ 2*k^2) (c : ℕ) :
    let n := Fintype.card V
    let L := law G Q x d k c
    0 < L.card ∧ n^c*(L.filter fun A => ¬within G Q x k (rate n c) A).card ≤ L.card := by
  classical
  have r := resources G x k c
  dsimp only [law]
  rw [Multiset.card_map,Multiset.filter_map,Multiset.card_map]
  refine ⟨r.1,?_⟩
  change _ * ((space G x k c).filter _).card ≤ (space G x k c).card
  apply le_trans _ (chance ok (pow_pos Fintype.card_pos 2) k c)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y h
  obtain ⟨m,z⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨m,by_contra (fun t => z (correct ok ne hk bal m t))⟩

omit [Nonempty V] in
theorem compare (pr : Preserves G H P) (sub : Q ⊆ Density.active G P) {A : Graph V}
    (opt : x.Optimal G Q d) (h : within G Q x k F A) :
    cheap G H Q d k F A := by
  intro s
  obtain ⟨y,hy,b,m⟩ := Rounding.integral pr.1 s
  have a := opt.2 y hy
  rw [b,m,mul_one] at a
  have t := ReachabilityPreservers.terminals pr Q
    (sub.trans ((filter_subset _ _).trans (filter_subset _ _))) (by
    intro p hp
    obtain ⟨e,z⟩ := mem_filter.mp (sub hp)
    exact ⟨z,(Search.from_spec _ _ _).mp (mem_filter.mp e).2⟩)
  refine ⟨h.1,(selected opt.1).trans (Nat.mul_le_mul_left _ (card_le_card h.2.1)),
    Nat.le_of_mul_le_mul_right (h.2.2.trans ?_) opt.1.positive⟩
  rw [mul_assoc (F*k)]
  exact Nat.mul_le_mul_left _ (max_le a (Nat.mul_le_mul_right _ (max_le t.1 t.2)))
end ReachabilityPreservers.Rounding
