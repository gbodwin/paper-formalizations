import Oracle.Random

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V A B : Type} {k : ℕ} {G : SimpleGraph V} {X : Finset V} {r v : V}

def Program.map (f : A → B) : {k : ℕ} → Program V A k → Program V B k
  | _, .ret x => .ret (f x)
  | _, .ask x y z t u => .ask x y z (t.map f) (u.map f)
  | _, .draw s h g => .draw s h fun x => (g x).map f

@[simp] theorem Program.mapE (t : Program V A k) (f : A → B) (g : B → ℚ) :
    (t.map f).E G g = t.E G (fun a => g (f a)) := by
  induction t <;> simp_all [Program.E,map]

def coin (h : X.Nonempty) (r v : V) : Program V ℚ 1 :=
  .draw X h fun z => .ask r v z (.ret 1) (.ret 0)

def rate (G : SimpleGraph V) (r : V) (X : Finset V) (v : V) : ℚ :=
  (desc G r X v).card / (X.card : ℚ)

theorem coinE (h : X.Nonempty) (f : ℚ → ℚ) :
    (coin h r v).E G f = rate G r X v * f 1 + (1-rate G r X v)*f 0 := by
  have hn : (X.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp only [coin,Program.E,rate,desc]
  have eq (z : V) : (if Bet G r v z then f 1 else f 0) =
      (if Bet G r v z then f 1 - f 0 else 0) + f 0 := by split <;> ring
  simp_rw [eq]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

def sample (h : X.Nonempty) (r v : V) : (m : ℕ) → Program V ℚ m
  | 0 => .ret 0
  | m+1 => (coin h r v).bind fun x => (sample h r v m).map fun y => x+y

theorem moments (h : X.Nonempty) (m : ℕ) (p : ℚ) (ep : p = rate G r X v) :
    (sample h r v m).E G id = m*p ∧
    (sample h r v m).E G (fun x => x^2) = m*p*(1-p)+(m*p)^2 := by
  induction m with
  | zero => simp [sample,Program.E]
  | succ m ih =>
    have sq (x : ℚ) : (sample h r v m).E G (fun y => (x+y)^2) =
        (x^2 + 2*x*(m*p)) + (m*p*(1-p)+(m*p)^2) := by
      simp_rw [show ∀ y : ℚ, (x+y)^2 = (x^2 + 2*x*id y)+y^2 from fun y => by simp; ring]
      rw [Program.addE,Program.addE,Program.const,Program.scale,ih.1,ih.2]
    have mean (x : ℚ) : (sample h r v m).E G (fun y => x+y) = x + m*p :=
      (Program.addE _ (fun _ => x) id).trans (by rw [Program.const,ih.1])
    simp only [sample,Program.E_bind,Program.mapE,coinE,← ep,id_eq,mean,sq,Nat.cast_succ]
    constructor <;> ring

theorem variance (h : X.Nonempty) (m : ℕ) (p : ℚ) (ep : p = rate G r X v) :
    (sample h r v m).E G (fun x => (x-m*p)^2) = m*p*(1-p) := by
  obtain ⟨mean,sq⟩ := moments h m p ep
  simp_rw [show ∀ x : ℚ, (x-m*p)^2 = x^2 + (-2*m*p)*id x + (m*p)^2 from fun x => by simp; ring]
  rw [Program.addE,Program.addE,Program.const,Program.scale,mean,sq]
  ring

def accept (D : ℕ) (x : ℚ) := (7:ℚ)*4096/24 ≤ x ∧ x ≤ 5*4096*D/12
def Good (G : SimpleGraph V) (D : ℕ) (r : V) (X : Finset V) (v : V) (b : Prop) :=
  (b → Split G D r X v) ∧
  (X.card ≤ 3*D*(desc G r X v).card ∧ 3*(desc G r X v).card ≤ X.card+2 → b)

theorem gap {D : ℕ} (hd : 0 < D) (big : 16 ≤ X.card) (hv : v ∈ X)
    (p : ℚ) (ep : p = rate G r X v) (x : ℚ)
    (bad : ¬Good G D r X v (accept D x)) :
    6*(4096*D*p) ≤ (x-4096*D*p)^2 := by
  have n : (16:ℚ) ≤ X.card := by exact_mod_cast big
  have d : (1:ℚ) ≤ D := by exact_mod_cast hd
  have pos : (0:ℚ) < X.card := by linarith
  have eq : p*X.card = (desc G r X v).card := by rw [ep,rate,div_mul_cancel₀ _ pos.ne']
  have pd : (D:ℚ)*p*X.card = D*((desc G r X v).card : ℚ) := by rw [mul_assoc,eq]
  have lower (l : X.card ≤ 3*D*(desc G r X v).card) : 1 ≤ 3*(D:ℚ)*p := by
    apply le_of_mul_le_mul_right _ pos
    have a : (X.card : ℚ) ≤ 3*D*((desc G r X v).card : ℚ) := by exact_mod_cast l
    linarith
  have upper (l : 3*(desc G r X v).card ≤ X.card+2) : 8*p ≤ 3 := by
    apply le_of_mul_le_mul_right _ pos
    have a : 3*((desc G r X v).card : ℚ) ≤ X.card+2 := by exact_mod_cast l
    linarith
  suffices 160 ≤ x-4096*D*p ∧ 4096*D*p ≤ 12*(x-4096*D*p) ∨
      160 ≤ 4096*D*p-x ∧ 4096*D*p ≤ 12*(4096*D*p-x) by
    rcases this with ⟨a,b⟩|⟨a,b⟩ <;> nlinarith [mul_self_le_mul_self (by norm_num : (0:ℚ) ≤ 160) a,
      mul_le_mul_of_nonneg_right a (le_trans (by norm_num) a)]
  by_cases h : accept D x
  · have s : ¬Split G D r X v := fun e => bad ⟨fun _ => e,fun _ => h⟩
    unfold Split at s
    push Not at s
    obtain ⟨l,u⟩ := h
    by_cases c : X.card ≤ 4*D*(desc G r X v).card
    · have a : (X.card:ℚ)+1 < 2*((desc G r X v).card : ℚ) := by exact_mod_cast s hv c
      have t : 1 ≤ 2*p := le_of_mul_le_mul_right (by linarith) pos
      right; constructor <;> nlinarith
    · have a : 4*(D:ℚ)*((desc G r X v).card : ℚ) < X.card := by exact_mod_cast lt_of_not_ge c
      have t : 4*(D:ℚ)*p ≤ 1 := le_of_mul_le_mul_right (by linarith) pos
      left; constructor <;> linarith
  · have t := not_not.mp (show ¬¬(_ ∧ _) from fun q => bad ⟨fun e => (h e).elim,fun l => (q l).elim⟩)
    have a := lower t.1
    have b := upper t.2
    unfold accept at h
    by_cases c : (7:ℚ)*4096/24 ≤ x
    · have := lt_of_not_ge (fun e => h ⟨c,e⟩)
      left; constructor <;> nlinarith
    · right; constructor <;> linarith

end
end Oracle
