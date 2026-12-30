import RatioRows
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}

variable {X : Type} {B j : Nat}
theorem anyBase (B : Nat) (s : List X) (w : X → Nat) (a j : Nat) :
    ∃ b, count s (fun x => a ≤ w x ∧ w x < a*B^j) ≤
      j * count s (fun x => b ≤ w x ∧ w x < B*b) := by
  induction j with
  | zero => exact ⟨a,by simp [count,select]⟩
  | succ j ih =>
    obtain ⟨b,ih⟩ := ih
    let c := a*B^j
    let low := fun x => a ≤ w x ∧ w x < c
    let high := fun x => c ≤ w x ∧ w x < B*c
    let both := fun x => a ≤ w x ∧ w x < a*B^(j+1)
    let mid := fun x => b ≤ w x ∧ w x < B*b
    have sum : count s both ≤ count s low + count s high := by
      have split := part (select s both) (fun x => w x < c)
      have l : count (select s both) (fun x => w x < c) ≤ count s low :=
        Nat.le_trans (weaker (Q := low) (fun x h e => ⟨(sel.mp h).2.1,e⟩)) (mono sub)
      have h : count (select s both) (fun x => ¬ w x < c) ≤ count s high := by
        refine Nat.le_trans (weaker (Q := high) ?_) (mono sub)
        intro x hx e
        have step := (sel.mp hx).2.2
        rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ B] at step
        exact ⟨Nat.le_of_not_lt e,step⟩
      change _ + _ = count s both at split
      omega
    change count s low ≤ j * count s mid at ih
    by_cases le : count s high ≤ count s mid
    · refine ⟨b,?_⟩
      change count s both ≤ (j+1)*count s mid
      rw [Nat.succ_mul]; omega
    · refine ⟨c,?_⟩
      change count s both ≤ (j+1)*count s high
      have := Nat.mul_le_mul_left j (Nat.le_of_not_ge le)
      rw [Nat.succ_mul]; omega

theorem largeBand (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (hn : 0<vs.length) (pb : 0<B) (space : vs.length < B^j) :
    ∃ U, Yield vs.length (ps.length + 16*B*vs.length) U ∧ s.length ≤ 4*j*U := by
  let w := fun x : P × V => mass s Prod.fst x.1
  obtain ⟨L,hi⟩ := anyBase B s w 1 j
  have cover : s.length ≤ count s (fun x => 1 ≤ w x ∧ w x < 1*B^j) := by
    apply D.nd.length_le_of_subset
    intro x hx
    exact sel.mpr ⟨hx,List.length_pos_of_mem (sel.mpr ⟨hx,rfl⟩),
      by rw [Nat.one_mul]; exact Nat.lt_of_le_of_lt (D.rowBound _) space⟩
  let win := fun r => L ≤ mass s Prod.fst r ∧ mass s Prod.fst r < B*L
  let l := select ps win
  let t := select s (fun x => win x.1)
  have dt : Data (restrict E (inc t)) t l vs :=
    ⟨(D.subsetRows sub).sys,sub.nodup D.nd,sub.nodup D.labels,D.vertices,
      fun x m => sel.mpr ⟨D.row _ (sel.mp m).1,(sel.mp m).2⟩,fun _ m => D.col _ (sel.mp m).1⟩
  have lo : l.length*L ≤ t.length := by
    apply minimum t Prod.fst l L dt.labels
    intro q hq
    have a := (sel.mp hq).2
    rw [fixedRow s win a]
    exact a.1
  obtain ⟨U,⟨_,_,_,_,_,_,_,sys,a,g,v,b,h⟩,cost⟩ := ratioRows dt o
    (fun k => (free k).restrictTo (inc t)) hn pb lo
    (fun _ m => Nat.le_trans (mono sub) (Nat.le_of_lt (sel.mp m).2.2))
  refine ⟨U,⟨_,_,_,_,_,_,_,sys,a,g,v,Nat.le_trans b
    (Nat.add_le_add_right sub.length_le _),h⟩,?_⟩
  exact Nat.le_trans (Nat.le_trans cover hi)
    (Nat.le_trans (Nat.mul_le_mul_left j cost) (Nat.le_of_eq (by ac_rfl)))

end Bridge.Clean.Hop.Core
