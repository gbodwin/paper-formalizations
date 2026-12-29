import PartialEFT.Torus
namespace PartialEFT.Suzuki.Return
variable {K : Type} [Field K] (T : Twist K)

inductive Generator (K : Type) [Field K] where
  | R | S | L | X
  | D (a b s : K) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0)

def act : Generator K → Space K → Space K
  | .R => move rho
  | .S => move sigma
  | .L => move long
  | .X => move short
  | .D a b s _ _ _ => diagonal T a b s

/-- The head of the word acts last. -/
def word : List (Generator K) → Space K → Space K
  | [],v => v
  | g::r,v => act T g (word r v)

def unit (K : Type) [Field K] (i : ℕ) : Space K := fun j => if j.val=i then 1 else 0

def inverseTest (M N : Op) (j : Fin 26) :=
  mask ((N j.val).flatMap (fun s => M (s%26))) = mask [j.val]

def compose (N M : Op) : Op := fun j => (N j).flatMap fun s => M (s%26)

theorem inverse_table :
    ∀ j : Fin 26, inverseTest rho rho j ∧ inverseTest sigma sigma j ∧
      inverseTest long long j ∧ inverseTest short (compose short (compose short short)) j := by
  unfold inverseTest
  decide +kernel

variable [CharP K 2]

theorem move_injective {M N : Op} (h : ∀ j, inverseTest M N j) :
    Function.Injective (move M (K := K)) := by
  have inv : Function.LeftInverse (move N) (move M (K := K)) := by
    intro z
    funext j
    have e := same (atSlot z) (h j)
    rw [flat] at e
    change move N (move M z) j = total (atSlot z) [j.val] at e
    simpa [total,atSlot,slot,Nat.mod_eq_of_lt j.isLt] using e
  exact inv.injective

theorem act_injective (g : Generator K) : Function.Injective (act T g) := by
  cases g with
  | R => exact move_injective (N := rho) fun j => (inverse_table j).1
  | S => exact move_injective (N := sigma) fun j => (inverse_table j).2.1
  | L => exact move_injective (N := long) fun j => (inverse_table j).2.2.1
  | X => exact move_injective (N := compose short (compose short short)) fun j =>
      (inverse_table j).2.2.2
  | D a b s ha hb hs =>
    intro x y e
    funext i
    have nz : s*character T a b (weight i.val) ≠ 0 := by
      have aa : T.aut a ≠ 0 := by simpa using ha
      have bb : T.aut b ≠ 0 := by simpa using hb
      simp [character,ha,hb,hs,aa,bb]
    exact mul_left_cancel₀ nz (congrFun e i)

omit [CharP K 2] in
theorem move_scalar (M : Op) (s : K) (x : Space K) :
    move M (s • x) = s • move M x := by
  funext j
  simp only [move,total,Pi.smul_apply,smul_eq_mul]
  rw [← List.sum_map_mul_left]
  rfl

omit [CharP K 2] in
theorem act_scalar (g : Generator K) (s : K) (x : Space K) :
    act T g (s • x) = s • act T g x := by
  cases g with
  | R | S | L | X => exact move_scalar _ _ _
  | D a b d ha hb hd =>
    funext i
    simp only [act,diagonal,Pi.smul_apply,smul_eq_mul]
    ring

theorem separate (r : List (Generator K)) (s : K) :
    word T r (unit K 1) ≠ s • word T r (unit K 0) := by
  induction r with
  | nil =>
    intro h
    have a := congrFun h 1
    simp [word,unit] at a
  | cons g r ih =>
    intro h
    rw [word,word,← act_scalar] at h
    exact ih (act_injective T g h)

variable {T} {B : Book}

omit [CharP K 2] in
theorem seed (bound : ∀ j < 1024, ∀ t ∈ (B j).row, t < 17576) (cert : ∀ j < 1024, test B j = true) (d : ℕ) (h : d=0 ∨ d=1) :
    Relations T B (unit K d) (unit K 1) := by
  intro j hj
  apply vanish
  intro t ht
  obtain ⟨_,i,k⟩ := (passed cert j hj).1 t ht
  have c := bound j hj t ht
  simp only [term,atSlot,slot,first,second,third,unit]
  split_ifs <;> simp <;> omega

theorem preserve (cert : ∀ j < 1024, test B j = true) (r : List (Generator K))
    {x y : Space K} (H : Relations T B x y) : Relations T B (word T r x) (word T r y) := by
  induction r with
  | nil => exact H
  | cons g r ih =>
    cases g with
    | R => exact ih.applyOp rho fun j hj => ⟨_,(passed cert j hj).2.1⟩
    | S => exact ih.applyOp sigma fun j hj => ⟨_,(passed cert j hj).2.2.1⟩
    | L => exact ih.applyOp long fun j hj => ⟨_,(passed cert j hj).2.2.2.1⟩
    | X => exact ih.applyOp short fun j hj => ⟨_,(passed cert j hj).2.2.2.2⟩
    | D a b s _ _ _ => exact ih.torus a b cert s

end PartialEFT.Suzuki.Return
