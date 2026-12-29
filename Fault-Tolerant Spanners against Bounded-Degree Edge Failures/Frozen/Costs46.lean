prelude
import Budget46
namespace Bits46
open JointCover Host Flow36 LocalGraph Event38
variable {U F : Type} [DecidableEq U] [DecidableEq F]
    {n : Nat} {f : State n} {r : Answer n U F} {c M R : Nat}

def Bounded (f : State n) (r : Answer n U F) (M R : Nat) :=
  ∀ k : Twin.Key (E n), k.1 ∈ graph f →
    cells (r.rows k) + (r.rows k).length + 1 ≤ M ∧ r.raw k ≤ R

theorem row_budget (phys : F → U × U) (v : V n → U) (G : List F) (L : Nat)
    (hc : 0 < c) (hr : Bounded f r M R) (i : E n × Nat) (hi : i ∈ tags f) :
    (menus phys v G L c f r i).length ≤ L*(M+M)+1 ∧
    base (menus phys v G L c f r i) ≤ c*(R+R) := by
  let g := Pad.via v (@id (E n))
  let P := Twin.decoded g r.raw r.rows
  let s := (Twin.scale (graph f) G (fun _ => 1) c r.raw r.rows).num
  have h (d : Bool) : (P (i.1,d)).length ≤ M ∧ mass (P (i.1,d)) Prod.fst ≤ R := by
    let k := (i.1,d)
    have z := decoded (Twin.endpoint g k).1 (r.raw k) (r.rows k)
    have b := hr k (Appendix.tagged.mp hi).1
    exact ⟨Nat.le_trans z.1 b.1,Nat.le_trans z.2 b.2⟩
  have ha := record_cap (g i.1).1 (g i.1).2 (Twin.units P s i.1)
    (Twin.backflow g phys L P s i.1)
  refine ⟨Nat.le_trans ha.1 (Nat.succ_le_succ ?_),Nat.le_trans ha.2 ?_⟩
  · apply Nat.le_trans (table ..)
    rw [Twin.pool,List.length_append,List.length_map,List.length_map]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (h false).1 (h true).1)
  · exact Nat.mul_le_mul (best_cap hc _ _) (Nat.add_le_add (h false).2 (h true).2)

theorem tags_le (f : State n) : (tags f).length ≤ n*n := by
  rw [tags,Appendix.oneJob,List.length_map,← inventory n]
  exact List.length_filter_le .. 

theorem path_cost (phys : F → U × U) (v : V n → U) (G : List F) (L : Nat)
    (hc : 0 < c) (hr : Bounded f r M R) (k : Nat) :
    let p := menus phys v G L c f r
    let w := bits (space p (tags f))
    (∀ i, (unpack [] p (tags f) i).2 ≤ n*n*(L*(M+M)+1)) ∧
    (∀ t ∈ tapes w k, t.length = k ∧ mass t List.length ≤ k*(n*n*bits (c*(R+R))+1)) := by
  let p := menus phys v G L c f r
  have z := row_budget phys v G L hc hr
  constructor
  · intro i
    apply Nat.le_trans (work ..)
    apply Nat.le_trans (mono (z := fun _ => L*(M+M)+1) (fun a ha => (z a ha).1))
    rw [mconst]
    exact Nat.mul_le_mul_right _ (tags_le f)
  · intro t ht
    have h := tape_bound (p := p) (xs := tags f) (b := bits (c*(R+R)))
      (fun a ha => Nat.le_trans (z a ha).2 (Nat.le_of_lt Nat.lt_log2_self)) ht
    exact ⟨h.1,Nat.le_trans h.2 (Nat.mul_le_mul_left _
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ (tags_le f))))⟩

theorem graph_cost (n P Q k : Nat) (hp : P ≤ Q) :
    let p := @coin (E n) P Q
    let w := bits (space p (allPairs n))
    (∀ i, (unpack false p (allPairs n) i).2 ≤ n*n*2) ∧
    (∀ t ∈ tapes w k, t.length = k ∧ mass t List.length ≤ k*(n*n*bits Q+1)) := by
  let p := @coin (E n) P Q
  constructor
  · intro i
    apply Nat.le_trans (work ..)
    change mass (allPairs n) (fun _ => 2) ≤ _
    rw [mconst,inventory]; exact Nat.le_refl _
  · intro t ht
    have h : ∀ a ∈ allPairs n, base (p a) ≤ 2^bits Q := by
      intro a _
      change P + (Q-P+0) ≤ _
      rw [Nat.add_zero,Nat.add_sub_of_le hp]
      exact Nat.le_of_lt Nat.lt_log2_self
    have z := tape_bound h ht
    rw [inventory] at z
    exact z
end Bits46
