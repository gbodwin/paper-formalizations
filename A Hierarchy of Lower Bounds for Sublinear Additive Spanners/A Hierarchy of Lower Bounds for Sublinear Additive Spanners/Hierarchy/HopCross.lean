import Hierarchy.HopStage
set_option autoImplicit false
namespace Hierarchy.Hop.Outer
open Classical
open Product (Stage index index_val localVal live)
noncomputable section
variable {P Q V S X : Type} {d t r c : ℕ}
variable (B : Net P Q V d t r c) (F : Frame P S X (r+1))

inductive edge : Stage X V r → Stage X V r → Prop where
  | inner (i : Fin (r+2)) (hi : live r i) (x : X) {a b : V}
      (e : (B.orient i).edge a b) : edge (i,x,some a) (i,x,some b)
  | bridge {i : ℕ} {x : X} {a : P} (hi : i < r+1) (ok : F.valid i x a) :
      edge (gate B r i x true a) (gate B r (i+1) (F.next i x a) false a)

abbrev Trip := Trek (edge B F) (level B)

variable {u v : Stage X V r} {n : ℕ}

theorem ascending (ht : 0 < t) (e : edge B F u v) : level B u < level B v := by
  cases e with
  | inner i hi x h => simp [level,localVal,hi,(B.orient i).rises _ _ h]
  | @bridge i x a hi _ => rw [bridge_rise B hi x]; omega

theorem progress (w : Trip B F u v n) (hn : n < t) :
    u.1.val ≤ v.1.val ∧ ∀ q : S × Q, desc F q.1 (B.ask q.2) u.1 u.2.1 v.1 v.2.1 := by
  induction w with
  | nil => exact ⟨le_rfl,fun _ => desc.refl _ _ _ _ _⟩
  | up e =>
    cases e with
    | inner => exact ⟨le_rfl,fun _ => desc.refl _ _ _ _ _⟩
    | bridge hi ok =>
      simp only [gate,index_val hi.le,index_val (show _+1 ≤ r+1 from hi)]
      exact ⟨by omega,fun _ => desc.next F _ _ hi ok⟩
  | down e =>
    cases e with
    | inner => exact ⟨le_rfl,fun _ => desc.refl _ _ _ _ _⟩
    | @bridge i x a hi _ => rw [bridge_rise B hi x] at hn; omega
  | join _ _ ih jh =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨e,g⟩ := jh (by omega)
    exact ⟨a.trans e,fun q => desc.trans F (b q) (g q)⟩

variable [Inhabited V]

theorem unit (q : S × Q) (e : edge B F u v) :
    bonus B F q v ≤ bonus B F q u + 1 ∧
    bonus B F q u ≤ bonus B F q v + r*(level B v - level B u) + 1 := by
  cases e with
  | inner i hi x h =>
    have := (B.orient i).unit q.2 _ _ h
    by_cases eq : x = trace B F q i
    · simp [bonus,level,amount,localVal,hi,eq,Nat.add_sub_add_left]
      omega
    · simp [bonus,eq]; omega
  | @bridge i x a hi ok =>
    have h := bridge_drop B F q hi ok
    rw [bridge_rise B hi x, Nat.add_sub_cancel_left]
    have := bonus_le B F q (gate B r i x true a)
    omega

theorem inside (w : Trip B F u v n) (hn : n < t) (eq : u.1 = v.1) :
    u.2.1 = v.2.1 ∧
    Trek (B.orient u.1).edge (B.orient u.1).level (u.2.2.getD default) (v.2.2.getD default) n := by
  induction w with
  | nil => exact ⟨rfl,.nil _⟩
  | up e =>
    cases e with
    | inner _ _ _ h => exact ⟨rfl,.up h⟩
    | bridge hi _ =>
      have h := congrArg Fin.val eq
      simp [gate, hi.le,show _+1 ≤ r+1 from hi] at h
  | down e =>
    cases e with
    | inner i hi _ h =>
      simp only [level, localVal, hi, ↓reduceIte, Option.elim, Nat.add_sub_add_left]
      exact ⟨trivial,.down h⟩
    | @bridge i x a hi _ => rw [bridge_rise B hi x] at hn; omega
  | @join x y z i j a b ih jh =>
    have ha := (progress B F a (by omega)).1
    have hb := (progress B F b (by omega)).1
    have he : x.1 = y.1 := Fin.ext (by omega)
    obtain ⟨ax,aw⟩ := ih (by omega) he
    obtain ⟨bx,bw⟩ := jh (by omega) (he.symm.trans eq)
    rw [← he] at bw
    exact ⟨ax.trans bx, .join aw bw⟩

theorem separate {k : ℕ} (q : S × Q) (w : Trip B F u v n) (hn : n < t)
    (bad : ¬cheap r k (bonus B F) q u v n) :
    u.2.1 = trace B F q u.1 ∧ v.2.1 = trace B F q v.1 := by
  unfold cheap at bad
  exact pin F (by omega) (by omega) (amount_le B q.2 v) ((progress B F w hn).2 q)
    (z := amount B q.2 u) (show bonus B F q u < bonus B F q v by omega)

end
end Hierarchy.Hop.Outer
