import WTWords
open Finset
namespace GraphRegularity.WT
open Machine Cost DPTime
variable {V : Type} [Fintype V] [DecidableEq V] {n r a : ℕ}
variable (e : Fin n ≃ V) (w : V → ℚ) (C : Fin r → Cut V) (d : ℕ)

def decode (X : Row n) := univ.filter (fun v => X[e.symm v])
theorem decode_encode (X : Finset V) : decode e (encode e X) = X := by
  ext; simp [decode,encode]

theorem encode_decode (X : Row n) : encode e (decode e X) = X := by
  ext; simp [decode,encode]

def fields (a : ℕ) (U X Y : Row n) : List (Fin r × Bool) → Timed Bool
  | [] => (true,1)
  | i::is =>
    let x := field e w C d a U X i
    let y := field e w C d a U Y i
    let t := fields a U X Y is
    (decide (x.1 = y.1) && t.1, x.2+y.2+6+t.2)

variable (h : ∀ i, Bits a (w i:ℝ)) (hd : d ≤ a)
include h hd
theorem fields_ok (U X Y : Finset V) (l : List (Fin r × Bool)) :
    let ans := fields e w C d a (encode e U) (encode e X) (encode e Y) l
    (ans.1 ↔ ∀ i ∈ l, (qCode w C d U X).2 i = (qCode w C d U Y).2 i) ∧
    ans.2 ≤ l.length*(2*fieldCharge n a+6)+1 := by
  induction l with
  | nil => simp [fields]
  | cons i l ih =>
    obtain ⟨hx,tx⟩ := field_ok e w C d h hd U X i
    obtain ⟨hy,ty⟩ := field_ok e w C d h hd U Y i
    dsimp only [fields]
    constructor
    · simp only [Bool.and_eq_true,decide_eq_true_eq,hx,hy,← Fin.ext_iff,ih.1,List.forall_mem_cons]
    · rw [List.length_cons,Nat.succ_mul]
      have t := ih.2
      omega

def keyCmp (a : ℕ) (U X Y : Row n) : Timed Bool :=
  let t := fields e w C d a U X Y ((List.finRange r) ×ˢ [true,false])
  (decide (count X = count Y) && t.1,t.2+20*n+20)
def keyCharge (n r a : ℕ) := (r*2)*(2*fieldCharge n a+6)+1+20*n+20

theorem cmp_eq (U X Y : Finset V) :
    (keyCmp e w C d a (encode e U) (encode e X) (encode e Y)).1 =
    (TableRun.compareKeys w C d U X Y).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [TableRun.cmp_iff,keyCmp]
  dsimp only
  rw [Bool.and_eq_true,count_eq,count_eq,decide_eq_true_eq,
    (fields_ok e w C d h hd U X Y _).1,Prod.ext_iff,funext_iff]
  have all (i : Fin r × Bool) : i ∈ (List.finRange r) ×ˢ [true,false] := by
    rcases i with ⟨j,b⟩
    cases b <;> simp
  simp only [all,forall_const]
  rw [Fin.ext_iff]
  rfl

theorem cmp_time (U X Y : Row n) :
    (keyCmp e w C d a U X Y).2 ≤ keyCharge n r a := by
  have z := (fields_ok e w C d h hd (decode e U) (decode e X) (decode e Y)
    ((List.finRange r) ×ˢ [true,false])).2
  simp only [encode_decode] at z
  rw [List.length_product,List.length_finRange] at z
  exact Nat.add_le_add_right (Nat.add_le_add_right z _) _

end GraphRegularity.WT
