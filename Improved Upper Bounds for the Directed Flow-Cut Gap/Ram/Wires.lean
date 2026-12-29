import Ram.Polynomial
import Ram.Layer
namespace Directed.Ram
open Finset Maker Serial Adaptive Difference
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop}
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}

def wireSort (l : List (Pair V × V)) := @sift _ indexOrd l
def wiring (l : List (Pair V × V)) (K : ℕ) (w : Family V) :=
  let z := wireSort l
  let x := z.1.map fun e => bars (ticks K (w e.1 e.2))
  (x,z.2+(12+familyRead (Fintype.card V))*x.length+5*(x.map List.length).sum)

theorem wire_sort (l : List (Pair V × V)) (hl : l.toFinset = P ×ˢ U) (hd : l.Nodup) :
    (wireSort l).1 = indices P U ∧ (wireSort l).2 ≤ sortFee (Fintype.card V^3) := by
  have b : l.length ≤ Fintype.card V^3 := by
    rw [← List.toFinset_card_of_nodup hd,hl,card_product,pow_succ]
    exact Nat.mul_le_mul (Fair.card_bound P) (card_le_univ _)
  let _ := @indexOrd V _
  refine ⟨?_,sort_le b⟩
  rw [wireSort,(sift_spec l).1]
  apply congrArg (@arrange _ indexOrd)
  convert hl using 2

theorem wire_spec (s : Stable G K P U w B) (kn : K ≤ Fintype.card V)
    (l : List (Pair V × V)) (hl : l.toFinset = P ×ˢ U) (hd : l.Nodup) :
    let n := Fintype.card V
    let x := wiring l K w
    x.1 = wires P U (Serial.table K w) ∧
      x.2 ≤ sortFee (n^3)+(12+familyRead n)*n^3+5*n^4 := by
  obtain ⟨a,b⟩ := wire_sort l hl hd
  obtain ⟨e,f⟩ := lengths P U (Serial.table K w)
  rw [(join_spec _).1] at e
  dsimp only [wiring]
  rw [a]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add b (Nat.mul_le_mul_left _ f))
    (Nat.mul_le_mul_left _ (e.trans_le (Serial.count s kn).2))⟩

theorem read_pair (w : Family V) (j : Pair V) (h : j ∈ P) (i : V) :
    let rows := Ram.table (keys P) (fun k => Ram.table (Ram.ids V) (w k))
    let a := get [] j rows
    let b := get 0 i a.1
    b.1 = w j i ∧ a.2+b.2+6 ≤ familyRead (Fintype.card V) := by
  intro rows a b
  have e : a.1 = Ram.table (Ram.ids V) (w j) :=
    get_eq _ _ (((keys_spec P).1 _).mpr h)
  have x := get_fee [] j rows
  have y := get_fee 0 i a.1
  rw [show rows.length=P.card by simp [rows,Ram.table,(keys_spec P).2]] at x
  rw [e,Ram.table,List.length_map,Ram.ids_size] at y
  unfold b
  rw [e,get_eq _ _ (Ram.ids_all i)]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add (x.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Fair.card_bound P)) _)) y) _⟩

theorem distinct_pairs (G : V → V → Prop) [DecidableRel G] :
    (beginPairs G K).1.Nodup := by
  rw [beginPairs,skim_eq]
  have h : (Ram.ids V).Nodup := sort_nodup ..
  exact (h.product h).filter _
end Directed.Ram
