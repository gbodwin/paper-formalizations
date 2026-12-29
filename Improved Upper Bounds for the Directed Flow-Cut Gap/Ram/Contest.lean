import Ram.Prepare
namespace Directed.Ram
open Finset Difference Maker Adaptive Serial Ties
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}

def keys (P : Finset (Pair V)) := (ordered P).map Subtype.val
omit [Fintype V] in
theorem keys_spec (P : Finset (Pair V)) :
    (∀ i, i ∈ keys P ↔ i ∈ P) ∧ (keys P).length = P.card := by
  refine ⟨fun i => ?_,by rw [keys,List.length_map,(sorted P).2.2]⟩
  rw [keys,List.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩; exact j.property
  intro h
  exact ⟨⟨i,h⟩,List.mem_toFinset.mp (by rw [(sorted P).2.1]; exact mem_attach ..),rfl⟩

def reports (K : ℕ) (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) :=
  write (keys P) (prepare G K U w B)

def emptyReport : Report (Node V) := ⟨fun _ _ => [],[],0,0⟩
def reportFee (n : ℕ) := 1+n^2*(prepFee n+7)

theorem reports_spec (s : Ready G K P U w B) (hk : 0 < K) (kn : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let t := reports G K P U w B
    t.2 ≤ reportFee n ∧ ∀ j ∈ P, (get emptyReport j t.1).1 = machine G K U w B j ∧
      (get emptyReport j t.1).2 ≤ 1+5*n^2 := by
  intro n t
  obtain ⟨m,l⟩ := keys_spec P
  have b := l.trans_le (Fair.card_bound P)
  constructor
  · apply le_trans (write_fee (l:=keys P) (f:=prepare G K U w B)
      (fun j e => (prepare_spec G s hk kn ⟨j,(m _).mp e⟩).2))
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _
  intro j e
  unfold t reports
  rw [write_eq,get_eq _ _ ((m j).mpr e)]
  refine ⟨(prepare_spec G s hk kn ⟨j,e⟩).1,?_⟩
  apply (get_fee ..).trans
  rw [table,List.length_map]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _

def voteFee (n : ℕ) :=
  30+n^2*(18+2*(1+5*n^2)+n*10)+sortFee (n^3)+
    n^3*(24+2*familyRead n)+10*n^4+sortFee (n^2)
def contestFee (n : ℕ) := reportFee n+voteFee n+stageFee n
variable (past : List (Finset V)) (log : Log V)
def dispatch (K : ℕ) (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) :=
  let n := Fintype.card V
  let t := reports G K P U w B
  let z := fun j => (get emptyReport j t.1).1
  let fresh := fun j => if j ∈ P then quote K U (z j)
    else propose (policy G) past log P U w B j
  let y := Online.cache P fresh
  let b := booth n (wires P U (Serial.table K w)) (wires P U (Serial.table K y))
  let o := if b.1 then (y,4*B) else (w,B)
  (o,t.2+voteFee n+(b.2+∑ j ∈ P, ((z j).gates+(z j).paths*pathRate n)))

theorem dispatch_spec (s : Ready G K P U w B) (hk : 0 < K) (kn : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let v := dispatch G past log K P U w B
    v.1 = Ties.cached (policy G) past log (logarithmic n) P U w B ∧ v.2 ≤ contestFee n := by
  intro n v
  obtain ⟨a,b⟩ := reports_spec G s hk kn
  obtain ⟨x,y⟩ := native_spec G past log s hk kn
  let z := fun j => (get emptyReport j (reports G K P U w B).1).1
  have f : (fun j => if j ∈ P then quote K U (z j) else propose (policy G) past log P U w B j) =
      (fun j => if j ∈ P then quote K U (machine G K U w B j) else propose (policy G) past log P U w B j) := by
    funext j; split
    next h => rw [show z j = _ from (b j h).1]
    rfl
  have r : (∑ j ∈ P, ((z j).gates+(z j).paths*pathRate n)) =
      ∑ j ∈ P, ((machine G K U w B j).gates+(machine G K U w B j).paths*pathRate n) := by
    exact sum_congr rfl fun j h => by rw [show z j = _ from (b j h).1]
  unfold z at f r
  unfold n at r
  simp only [native,Program.cache_eq] at x y
  simp only [v,dispatch,f,r]
  exact ⟨x,Nat.add_le_add (Nat.add_le_add_right a _) y⟩
end Directed.Ram
