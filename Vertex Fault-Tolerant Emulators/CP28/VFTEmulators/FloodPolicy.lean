import VFTEmulators.FloodEnd
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)
variable {R : Bag c} {k : K c} {j : J c} {i n : I c} {b e : Node c}

def prefAux (G : Graph V) : V → V → Finset V
 | x i,w _ | w _,x i | x i,z | z,x i | x i,u | u,x i => nb G (x i)
 | y i,a _ | a _,y i => nb G (y i)
 | w k,a j | a j,w k => markW G k j
 | y i,v | v,y i => stem i
 | u,v | v,u => cut c
 | v,a _ | a _,v => nb G v
 | t i l,y _ | y _,t i l => nb G (t i l)
 | _,_ => ∅
def pref (G : Graph V) : Sym2 V → Finset V :=
  Sym2.lift ⟨prefAux G, by intro b e;cases b <;> cases e <;> rfl⟩
def predicate (R : Bag c) (e : Sym2 V) :=
  forces (input c) (H R e) costW ff 5 (orientation e).1 (orientation e).2
def chosen (R : Bag c) (e : Sym2 V) :=
  chooseFaults (predicate R e) (pref (H R e) e)
theorem sound (h : s(b,e) ∈ span R) : predicate R s(b,e) (chosen R s(b,e)) := by
  have yes : ∃ T, predicate R s(b,e) T := ((rule R _).mp h).2
  unfold chosen chooseFaults
  split_ifs with a1
  · exact a1
  exact yes.choose_spec
theorem preferred {T : Finset V} (g : Force R b e T) (h : prefAux (H R s(b,e)) b e = T) :
    chosen R s(b,e) = T := by
  have pos : predicate R s(b,e) T := by
    unfold predicate
    rcases Sym2.eq_iff.mp (orient_eq s(b,e)) with ⟨m,l⟩|⟨m,l⟩ <;> rw [m,l]
    · exact g
    have t1 := rev R g
    unfold Force at t1
    rw [Sym2.eq_swap (a := e)] at t1
    exact t1
  change chooseFaults _ (prefAux _ b e) = _
  rw [h,chooseFaults,ite_eq_left pos]
theorem flat (e : Sym2 V) : projectEdge id e = e := orient_eq e
def view (R : Bag c) : VFTEmulators.Inter.View V (span R) 3 where
  G := span R
  π := id
  rank := rank
  F := chosen R
  inj := unique.injOn
  inc := by intro e a1;rw [flat];exact a1
  unique := by intro e _ g _ eq;simpa only [flat] using eq
def excluded (R : Bag c) :=
  (univ : Finset (K c)).biUnion fun k1 => (univ : Finset (J c)).biUnion fun j1 => mid R k1 j1
theorem exclude (o : Room c) (ok : Calm R) : 4*(excluded R).card ≤ D := by
  have b1 := bi (univ : Finset (K c)) (fun k1 => (univ : Finset (J c)).biUnion (mid R k1))
    (fun k1 _ => bi _ _ (fun j1 _ => wallSize o ok k1 j1))
  simp only [card_univ,J,K,Fintype.card_prod,Fintype.card_fin] at b1
  apply (Nat.mul_le_mul_left 4 b1).trans
  have p1 : c.p ≤ ff := by rw [o.fval];omega
  apply le_trans _ (space o (by decide : 3 < 20))
  rw [show ff^3 = ff*(ff*ff) by ring]
  exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul p1
    (Nat.mul_le_mul_right _ (o.ag.trans p1)))

end
end VFTEmulators.Overflow
