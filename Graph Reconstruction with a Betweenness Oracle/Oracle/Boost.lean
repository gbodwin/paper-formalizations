import Oracle.Sampling

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {X : Finset V} {r v : V} {k D : ℕ}

def trial (h : X.Nonempty) (D : ℕ) (r v : V) : Program V Prop (4096*D) :=
  (sample h r v (4096*D)).map (accept D)

theorem trial_error (S : Star G r X) (hd : 0 < D) (big : 16 ≤ X.card) (hv : v ∈ X) :
    (trial ⟨_,S.root⟩ D r v).E G (fun b => bit (¬Good G D r X v b)) ≤ 1/6 := by
  let p := rate G r X v
  let t := sample (show X.Nonempty from ⟨_,S.root⟩) r v (4096*D)
  have pos : 0 < p := by
    have h := card_pos.mpr (show (desc G r X v).Nonempty from ⟨_,(claim17 S hv).root⟩)
    have : 0 < X.card := by omega
    unfold p rate
    positivity
  have w : 0 < (4096:ℚ)*D*p := by positivity
  have var : t.E G (fun x => (x-4096*D*p)^2) = 4096*D*p*(1-p) := by
    simpa [t] using variance (r := r) (v := v) (G := G) ⟨_,S.root⟩ (4096*D) p rfl
  unfold trial
  rw [Program.mapE]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 6*(4096*D*p) by positivity)
  rw [← Program.scale]
  apply le_trans _ (var.le.trans (by nlinarith))
  apply Program.mono
  intro x
  by_cases h : Good G D r X v (accept D x)
  · simp [bit,h,sq_nonneg]
  · simpa [bit,h] using gap hd big hv p (G := G) (r := r) rfl x h

def vote (a b c : Prop) := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)
def triple (t : Program V Prop k) : Program V Prop (k+k+k) :=
  t.bind fun a => t.bind fun b => t.map (vote a b)

theorem vote_error (t : Program V Prop k) {R : Prop → Prop}
    (ok : ∀ a b c, ¬R (vote a b c) → (¬R a ∧ ¬R b) ∨ (¬R a ∧ ¬R c) ∨ (¬R b ∧ ¬R c)) :
    (triple t).E G (fun x => bit (¬R x)) ≤ 3*(t.E G (fun x => bit (¬R x)))^2 := by
  let f := fun x => bit (¬R x)
  let q := t.E G f
  simp only [triple,Program.E_bind,Program.mapE]
  apply le_trans (b := t.E G (fun a => t.E G (fun b => t.E G
    (fun c => (f a*f b + f a*f c) + f b*f c))))
  · apply Program.mono; intro a
    apply Program.mono; intro b
    apply Program.mono; intro c
    by_cases h : ¬R (vote a b c)
    · rcases ok a b c h with ⟨ha,hb⟩|⟨ha,hc⟩|⟨hb,hc⟩ <;>
        simp [bit,f, *] <;> split_ifs <;> norm_num
    · have := bit₀ (¬R a)
      have := bit₀ (¬R b)
      have := bit₀ (¬R c)
      rw [bit,ite_eq_right h]; unfold f; positivity
  · have e (a b : Prop) : t.E G (fun c => (f a*f b + f a*f c) + f b*f c) =
        f a*f b + f a*q + q*f b := by
      rw [Program.addE,Program.addE,Program.const,Program.scale,Program.scale]
      unfold q; ring
    have d (a : Prop) : t.E G (fun b => f a*f b + f a*q + q*f b) = (2*q)*f a+q*q := by
      rw [Program.addE,Program.addE,Program.const,Program.scale,Program.scale]
      unfold q; ring
    simp_rw [e,d]
    rw [Program.addE,Program.const,Program.scale]
    unfold q f
    exact le_of_eq (by ring)

def rounds : ℕ → ℕ
  | 0 => 1
  | i+1 => rounds i + rounds i + rounds i

def err (i : ℕ) : ℚ := (1/2 : ℚ)^(2^i)/3

theorem err_pos (i : ℕ) : 0 < err i := by unfold err; positivity

theorem rounds_bound (i : ℕ) : rounds i ≤ (2^i)^2 := by
  induction i with
  | zero => simp [rounds]
  | succ i ih => rw [rounds,pow_succ 2 i]; nlinarith

theorem vote_logic (L U a b c : Prop) :
    let R := fun x : Prop => (x → L) ∧ (U → x)
    ¬R (vote a b c) → (¬R a ∧ ¬R b) ∨ (¬R a ∧ ¬R c) ∨ (¬R b ∧ ¬R c) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha,hb,hc,vote] <;> tauto

theorem boosted (X : Finset V) (r v : V) (hd : 0 < D) (big : 16 ≤ X.card) (hv : v ∈ X) (i : ℕ) :
    Solves (fun G => Star G r X) (fun G b => Good G D r X v b) (rounds i * (4096*D)) (err i) := by
  induction i with
  | zero =>
    rw [rounds,one_mul]
    refine ⟨trial ⟨v,hv⟩ D r v,fun G S => ?_⟩
    exact (trial_error S hd big hv).trans (by norm_num [err])
  | succ i ih =>
    obtain ⟨t,ht⟩ := ih
    rw [rounds,add_mul,add_mul]
    refine ⟨triple t,fun G S => ?_⟩
    apply (vote_error t (R := Good G D r X v) _).trans
    · have nonneg : 0 ≤ t.E G (fun b => bit (¬Good G D r X v b)) :=
        (Program.const t (G := G) 0).symm.le.trans (t.mono fun _ => bit₀ _)
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg (ht G S) 2) (by norm_num : (0:ℚ) ≤ 3)).trans
      unfold err
      rw [pow_succ 2 i,pow_mul]
      exact le_of_eq (by ring)
    · intro a b c
      exact vote_logic _ _ _ _ _

end
end Oracle
