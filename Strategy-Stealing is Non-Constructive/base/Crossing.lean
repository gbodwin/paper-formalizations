import Hex
namespace Steal.Hex.Parity

inductive Label | top | bot | left | right
open Label
def R : Label → Bool | top => true | _ => false
def B : Label → Bool | left => true | _ => false
def ok : Label → Label → Bool
| top,bot | bot,top | left,right | right,left => false
| _,_ => true
def w (x y : Label) : Bool := (R x && B y) || (B x && R y)
theorem sym (x y : Label) : w x y = w y x := by cases x <;> cases y <;> rfl
theorem tri (a b c : Label) (u : ok a b) (v : ok b c) (d : ok a c) :
    (w a b ^^ w b c) = w a c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction
theorem topEdge (a b : Label) (u : ok a b) (ha : a ≠ bot) (hb : b ≠ bot) :
    w a b = (B a ^^ B b) := by
  cases a <;> cases b <;> first | rfl | contradiction
theorem leftEdge (a b : Label) (u : ok a b) (ha : a ≠ right) (hb : b ≠ right) :
    w a b = (R a ^^ R b) := by
  cases a <;> cases b <;> first | rfl | contradiction

def path (f : Nat → Nat → Label) (i : Nat) : Nat → Bool
| 0 => R (f i 0)
| j+1 => path f i j ^^ w (f i j) (f i (j+1))

theorem impossible (n : Nat) (f : Nat → Nat → Label)
    (h : ∀ i j, i ≤ n → j < n → ok (f i j) (f i (j+1)))
    (v : ∀ i j, i < n → j ≤ n → ok (f i j) (f (i+1) j))
    (d : ∀ i j, i < n → j < n → ok (f i (j+1)) (f (i+1) j))
    (north : ∀ j, j ≤ n → f 0 j ≠ bot)
    (west : ∀ i, i ≤ n → f i 0 ≠ right)
    (south : ∀ j, j ≤ n → R (f n j) = false)
    (east : ∀ i, i ≤ n → B (f i n) = false) : False := by
  have vert (i j : Nat) (a : i < n) (b : j ≤ n) :
      path f (i+1) j = (path f i j ^^ w (f i j) (f (i+1) j)) := by
    induction j with
    | zero =>
      rw [path,path,leftEdge _ _ (v i 0 a b) (west _ (by omega)) (west _ (by omega))]
      cases R (f i 0) <;> cases R (f (i+1) 0) <;> rfl
    | succ j ih =>
      have p := tri _ _ _ (h i j (by omega) b) (d i j a b) (v i j a (by omega))
      have q := tri _ _ _ (d i j a b) (h (i+1) j a b) (v i (j+1) a b)
      rw [path,path,ih (by omega),← p,← q]
      simp only [Bool.xor_assoc]
  have upper (j : Nat) (u : j ≤ n) : path f 0 j = !(B (f 0 j)) := by
    induction j with
    | zero =>
      have a := north 0 u
      have b := west 0 u
      rw [path]
      cases eq : f 0 0 <;> first | rfl | contradiction
    | succ j ih =>
      rw [path,ih (by omega),topEdge _ _ (h 0 j (by omega) u)
        (north _ (by omega)) (north _ u)]
      cases B (f 0 j) <;> cases B (f 0 (j+1)) <;> rfl
  have lower (j : Nat) (u : j ≤ n) : path f n j = false := by
    induction j with
    | zero => exact south 0 u
    | succ j ih => simp [path,ih (by omega),w,south _ u,south j (by omega)]
  have edgeRight (i : Nat) (u : i ≤ n) : path f i n = true := by
    induction i with
    | zero => simp [upper,east]
    | succ i ih => simp [vert i n u (by omega),ih (by omega),w,east _ u,east i (by omega)]
  have := lower n (by omega)
  rw [edgeRight _ (by omega)] at this
  contradiction

variable {n : Nat} (A : Hand (Cell n))
noncomputable def tag (x : Cell n) : Label := by
  classical
  exact if A x then (if Reach true A x then top else bot)
        else if Reach false (fun i => ¬ A i) x then left else right

theorem reverseEdge (x y : Cell n) (h : edge x y) : edge y x := by
  simp [edge] at *
  omega

theorem valid (x y : Cell n) (h : edge x y) : ok (tag A x) (tag A y) := by
  have g := reverseEdge x y h
  have f (c : Bool) (W : Hand (Cell n)) (a : W x) (b : W y) :
      Reach c W x ↔ Reach c W y :=
    ⟨fun m => .step m h b,fun m => .step m g a⟩
  have fa := f true A
  have fb := f false (fun i => ¬ A i)
  unfold tag
  split <;> split <;> split <;> split <;> first | rfl | grind

theorem existsCross : ∀ (n : Nat), 0 < n → ∀ S : Hand (Cell n),
    Cross true S ∨ Cross false (fun i => ¬ S i) := by
  rintro (_|k) pos S
  · contradiction
  apply Classical.byContradiction
  intro none
  let t (i : Nat) := (⟨min i k,by omega⟩ : Fin (k+1))
  let f (i j : Nat) := tag S (t i,t j)
  apply impossible k f
  · intro i j a b
    apply valid
    simp [edge,t]; omega
  · intro i j a b
    apply valid
    simp [edge,t]; omega
  · intro i j a b
    apply valid
    simp [edge,t]; omega
  · intro j _
    unfold f tag
    split
    · rename_i r
      rw [ite_eq_left (Reach.first (by simp [start,coord,t]) r)]
      simp
    · split <;> simp
  · intro i _
    unfold f tag
    split
    · split <;> simp
    · rename_i r
      rw [ite_eq_left (Reach.first (by simp [start,coord,t]) r)]
      simp
  · intro j _
    have no : ¬ Reach true S (t k,t j) :=
      fun r => none (.inl ⟨_,by simp [finish,coord,t],r⟩)
    unfold f
    simp only [tag,no,↓reduceIte]
    split <;> first | rfl | split <;> rfl
  · intro i _
    have no : ¬ Reach false (fun a => ¬ S a) (t i,t k) :=
      fun r => none (.inr ⟨_,by simp [finish,coord,t],r⟩)
    unfold f
    simp only [tag,no,↓reduceIte]
    split <;> first | rfl | split <;> rfl
end Steal.Hex.Parity
