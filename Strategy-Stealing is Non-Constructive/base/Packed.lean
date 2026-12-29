import Banks
namespace Steal.Storage
open DFS Compute Code Tapes
variable {X S : Type}
theorem refineChecked {g : Rules S X} {P Q : Config S X → Prop} {x y : Config S X}
    (tr : Checked g P x y) (lift : ∀ z, P z → Q z) : Checked g Q x y := by
  induction tr with
  | last h => exact .last (lift _ h)
  | advance h _ ih => exact .advance (lift _ h) ih

def maskWidth (q : Identical) (s : Mask q.I) :=
  items (wireCost q) s.1 + items (wireCost q) s.2 + 2
theorem maskBound (q : Identical) (s : Mask q.I) :
    maskWidth q s ≤ (subsetRules q.C).size s * (len SMMMove q+2) := by
  have := itemBound _ s.1 _ (widthWire q)
  have := itemBound _ s.2 _ (widthWire q)
  simp only [maskWidth,subsetRules,Nat.add_mul]
  omega
def polynomialBits (B : Nat) := slotBound B*(B+2) + 4*B + 4
def gateState (q : Identical) (saved : Nat) (c : Config (Mask q.I) Bool) :=
  let n := len SMMMove q
  let area := saved + bits (fun _ => 1) (maskWidth q) c
  area + 4*n ≤ polynomialBits n ∧
  ∀ A T k, c = (.visit (A,T),k) →
    ∀ L R, q.C.layers = L ++ R →
    items (regCost q.v) (L.foldl (update A) []) ≤ n ∧
    ∀ e, (e = q.C.out ∨ ∃ M ∈ q.C.layers, ∃ j, (j,e) ∈ M) →
      (stream ((post e).flatMap (packOps q.u q.v))).length ≤ n ∧
      ∀ bank : List q.J, ∀ u v, post e = u ++ v →
        (u.foldl (op A bank) []).length ≤ n

def subcall (q : Identical) (saved : Nat) (A : List q.I) :=
  Checked (subsetRules q.C) (gateState q saved) (.visit ([],A),[])
    (.ret (solve (subsetRules q.C) A.length ([],A)),[])

def mainState (q : Identical) (c : Config (Position q.I) q.I) :=
  let saved := bits (wireCost q) (positionCost q) c + (3*q.xs.length+20)*(len SMMMove q+2)
  saved ≤ polynomialBits (len SMMMove q) ∧ ∀ s k, c = (.visit s,k) →
    subcall q saved s.own ∧ subcall q saved s.opp

theorem subtrace (q : Identical) (outside saved : Nat) (A : List q.I)
    (room : saved ≤ outside * (len SMMMove q+2) + 2)
    (call : Call q.C outside (slots q.xs.length (q.C.size+q.C.size)) A) :
    subcall q saved A := by
  apply refineChecked call
  intro c h
  have one : 1 ≤ len SMMMove q := by
    obtain ⟨i,_⟩ := q.live
    have a := List.length_pos_of_mem (q.cover i)
    have b := smmLen q
    omega
  have w := bitBound (subsetRules q.C) (fun _ => 1) _ _ (fun _ => one) (maskBound q) c
  obtain ⟨small,z⟩ := h
  have l := smmBudget q
  have le : outside + space (subsetRules q.C) c ≤ slotBound (len SMMMove q) := by omega
  have m := Nat.mul_le_mul_right (len SMMMove q+2) le
  rw [Nat.add_mul] at m
  constructor
  · unfold polynomialBits; omega
  · intro B T k eq L R el
    refine ⟨bankWidth _ _ _ _ el,?_⟩
    intro e he
    refine ⟨gateWidth q e he,?_⟩
    intro bank u v eu
    have t := ((z B T k eq L R el).2 e he).2 bank u v eu
    have f := smmLen q
    omega

def packed (q : Identical) (s : Position q.I) :=
  Checked (mm q.C q.C) (mainState q) (.visit s,[])
    (.ret (solve (mm q.C q.C) q.xs.length s),[])
theorem liftMain (q : Identical) (s : Position q.I) (ok : Verified q.C q.C q.xs.length s) :
    packed q s := by
  apply refineChecked ok
  intro c h
  obtain ⟨small,u⟩ := h
  have budget := smmBudget q
  have w := bitBound _ _ _ _ (widthWire q) (positionBound q) c
  have fit : bits (wireCost q) (positionCost q) c + (3*q.xs.length+20)*(len SMMMove q+2)
      ≤ (space (mm q.C q.C) c+3*q.xs.length+20)*(len SMMMove q+2)+2 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  constructor
  · have z := Nat.mul_le_mul_right (len SMMMove q+2) (Nat.le_trans small budget)
    unfold polynomialBits
    omega
  · intro t k e
    exact ⟨subtrace q _ _ _ fit (u t k e).1,subtrace q _ _ _ fit (u t k e).2⟩

def smmBits := ∀ q : Identical,
    (∃ i, answer q.C q.C q.xs = some i ∧ SMMMove.answers q (q.u i)) ∧
    ∀ i, packed q (ownStart q.xs i) ∧ packed q (oppStart q.xs i)
def mpBits := ∀ q : Minimum, ∃ i : Option (Fin q.n),
    MPMove.answers q [i.elim 0 (fun j => j.val+1)] ∧
    Checked (Order.game q.P)
      (fun c => bits (orderWidth q) (fun xs => items (orderWidth q) xs) c ≤
        bound (len MPMove q)) (.visit (elements q.n),[]) (.ret (true,some i),[])

theorem upper15 : smmBits := by
  intro q
  obtain ⟨ans,t,_⟩ := smmUpper q
  exact ⟨ans,fun i => ⟨liftMain _ _ (t i).1,liftMain _ _ (t i).2⟩⟩
theorem upper18 : mpBits := mpStorage

theorem main15 (hex : Hex.HexTheorem) (reisch : Reisch22) :
    BitHard SMMMove ∧ smmBits := ⟨theorem15_bits hex reisch,upper15⟩
theorem main18 (grier : Grier27) :
    BitHard MPMove ∧ mpBits := ⟨theorem18_bits grier,upper18⟩
end Steal.Storage
