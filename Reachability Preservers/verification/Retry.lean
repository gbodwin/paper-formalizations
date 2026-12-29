import ReachabilityPreservers

/- Algorithms 1 and 2 with the printed inclusive guard, rollback on failure,
independent uniform sampling with replacement, and a stop on the empty graph. -/
namespace ReachabilityPreservers.Retry
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {G P : Graph V} {R k : ℕ}

def running (R : ℕ) (G : Graph V) := 0 < G.card ∧ 2*R ≤ G.card

abbrev Reward (V : Type*) := Graph V → ℕ → ℚ

/-- X sees the graph and cumulative count of unsuccessful iterations after at
most f attempts. t breaks ties by service time, then by index. -/
def run (P : Graph V) (R k : ℕ) (X : Reward V) : ℕ → Cost V → Graph V → ℕ → ℚ
  | 0, _, H, j => X H j
  | f+1, t, H, j =>
    if running R H then
      (∑ x ∈ samples k H, if h : failed H P x then run P R k X f t H (j+1)
        else run P R k X f (advance t (winner H P t x h)) (H.erase (winner H P t x h)) j) /
      (samples k H).card
    else X H j

theorem density (P : Graph V) (k : ℕ) (H : Graph V) (u v : ℚ) :
    (∑ x ∈ samples k H, if failed H P x then u else v) =
      (samples k H).card * v + ((blocked H P).card : ℚ)^k * (u-v) := by
  calc
    _ = ∑ x ∈ samples k H, (v + if failed H P x then u-v else 0) := by
      refine sum_congr rfl fun x _ => ?_
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,failed_count]
      simp

theorem upper {X : Reward V} {f j : ℕ} {t : Cost V} (go : running R G) (u v w : ℚ)
    (bad : run P R k X f t G (j+1) ≤ u)
    (good : ∀ e ∈ G, Preserves G (G.erase e) P →
      run P R k X f (advance t e) (G.erase e) j ≤ v)
    (bound : (samples k G).card * v + ((blocked G P).card : ℚ)^k * (u-v) ≤ w*(samples k G).card) :
    run P R k X (f+1) t G j ≤ w := by
  rw [run,ite_eq_left go,div_le_iff₀
    (Nat.cast_pos.mpr (by rw [samples_card]; exact Nat.pow_pos go.1))]
  apply le_trans _ bound
  rw [← density]
  refine sum_le_sum fun x m => ?_
  split
  next h => simpa [h] using bad
  next h =>
    obtain ⟨a,b,_⟩ := winner_spec G P t m h
    simpa [h] using good _ a b

theorem lower {X : Reward V} {f j : ℕ} {t : Cost V} (go : running R G) (u v w : ℚ)
    (bad : u ≤ run P R k X f t G (j+1))
    (good : ∀ e ∈ G, Preserves G (G.erase e) P →
      v ≤ run P R k X f (advance t e) (G.erase e) j)
    (bound : w*(samples k G).card ≤ (samples k G).card * v + ((blocked G P).card : ℚ)^k * (u-v)) :
    w ≤ run P R k X (f+1) t G j := by
  rw [run,ite_eq_left go,le_div_iff₀
    (Nat.cast_pos.mpr (by rw [samples_card]; exact Nat.pow_pos go.1))]
  apply bound.trans
  rw [← density]
  refine sum_le_sum fun x m => ?_
  split
  next h => simpa [h] using bad
  next h =>
    obtain ⟨a,b,_⟩ := winner_spec G P t m h
    simpa [h] using good _ a b

theorem bounded (X : Reward V) (C : ℚ) (cap : ∀ H j, X H j ≤ C)
    (R k f : ℕ) (t : Cost V) (G : Graph V) (j : ℕ) : run P R k X f t G j ≤ C := by
  induction f generalizing t G j with
  | zero => exact cap _ _
  | succ f ih =>
    by_cases g : running R G
    · exact upper g C C C (ih _ _ _) (fun _ _ _ => ih _ _ _) (by simp [mul_comm])
    · rw [run,ite_eq_right g];exact cap _ _

theorem positive (X : Reward V) (cap : ∀ H j, 0 ≤ X H j)
    (R k f : ℕ) (t : Cost V) (G : Graph V) (j : ℕ) : 0 ≤ run P R k X f t G j := by
  induction f generalizing t G j with
  | zero => exact cap _ _
  | succ f ih =>
    by_cases g : running R G
    · exact lower g 0 0 0 (ih _ _ _) (fun _ _ _ => ih _ _ _) (by simp)
    · rw [run,ite_eq_right g];exact cap _ _

/-- Every possible prefix, including one ending during retries. -/
inductive Seen (P : Graph V) (R k : ℕ) : Cost V → Graph V → Graph V → Prop
  | now {t H} : Seen P R k t H H
  | wait {t H J} (go : running R H) {x : Fin k → V × V}
      (m : x ∈ samples k H) (h : failed H P x) (r : Seen P R k t H J) : Seen P R k t H J
  | step {t H J} (go : running R H) {x : Fin k → V × V}
      (m : x ∈ samples k H) (h : ¬failed H P x)
      (r : Seen P R k (advance t (winner H P t x h)) (H.erase (winner H P t x h)) J) :
      Seen P R k t H J

theorem sound {J : Graph V} {t : Cost V} (p : Seen P R k t G J) :
    Preserves G J P ∧ (¬running R J → J.card = 0 ∨ J.card < 2*R) := by
  refine ⟨?_,by unfold running;omega⟩
  induction p with
  | now => exact ⟨by rfl,fun _ _ => id⟩
  | wait _ _ _ _ ih => exact ih
  | step _ m h _ ih => exact (winner_spec _ _ _ m h).2.1.trans ih

variable [Fintype V] (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
  (rp : RP V P.card S.card ≤ R)
include src rp

theorem half (g : running R G) (k : ℕ) :
    (2 : ℚ)^k * ((blocked G P).card : ℚ)^k ≤ (samples k G).card := by
  rw [samples_card]
  have h := (Nat.mul_le_mul_left 2 ((blocked_le G P S src).trans rp)).trans g.2
  have a := Nat.pow_le_pow_left h k
  rw [mul_pow] at a
  exact_mod_cast a

theorem half_once (g : running R G) (hk : 0 < k) :
    2 * ((blocked G P).card : ℚ)^k ≤ (samples k G).card := by
  have a : (2 : ℚ) ≤ 2^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) hk
  exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (half S src rp g k)

def still (R : ℕ) : Reward V := fun H _ => if running R H then 1 else 0

def anyFailure : Reward V := fun _ j => if j = 0 then 0 else 1

def count : Reward V := fun _ j => j

/-- A finite-horizon tail for the unmodified retry instruction. -/
theorem timeout (hk : 0 < k) (f : ℕ) (t : Cost V) (G : Graph V) (j : ℕ) :
    (f : ℚ) * run P R k (still R) f t G j ≤ 2*G.card := by
  induction f generalizing t G j with
  | zero => simp
  | succ f ih =>
    by_cases go : running R G
    · have h : (f : ℚ)*run P R k (still R) (f+1) t G j ≤ 2*G.card-1 := by
        by_cases z : f = 0
        · have e : (1 : ℚ) ≤ G.card := by exact_mod_cast go.1
          rw [z,Nat.cast_zero,zero_mul]
          linarith
        have fp : 0 < (f : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
        rw [mul_comm,← le_div_iff₀ fp]
        apply upper go (2*G.card/f) ((2*G.card-2)/f)
        · rw [le_div_iff₀ fp,mul_comm];exact ih _ _ _
        · intro e m _
          rw [le_div_iff₀ fp,mul_comm]
          apply (ih _ _ _).trans
          rw [card_erase_of_mem m,Nat.cast_sub go.1,Nat.cast_one]
          linarith
        · rw [← sub_div,← mul_div_assoc,← mul_div_assoc,← add_div,div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ fp.le
          linarith [half_once S src rp go hk]
      have w := bounded (P := P) (still R) 1 (by intro H l;unfold still;split <;> simp)
        R k (f+1) t G j
      rw [Nat.cast_succ]
      linarith
    · rw [run,ite_eq_right go,still,ite_eq_right go,mul_zero]
      positivity

/-- The expected number of failures, truncated after any number of attempts. -/
theorem expected (hk : 0 < k) (f : ℕ) (t : Cost V) (G : Graph V) (j : ℕ) :
    run P R k count f t G j ≤ j + (G.card : ℚ) := by
  induction f generalizing t G j with
  | zero => simp [run,count]
  | succ f ih =>
    by_cases go : running R G
    · apply upper go (j+1+(G.card : ℚ)) (j+(G.card : ℚ)-1)
      · simpa using ih t G (j+1)
      · intro e m _
        apply (ih _ _ _).trans
        rw [card_erase_of_mem m,Nat.cast_sub go.1,Nat.cast_one]
        linarith
      · linarith [half_once S src rp go hk]
    · simp [run,go,count]

/-- Claim 2, with arbitrary adaptive costs and the inclusive threshold. -/
theorem first (k f : ℕ) (t : Cost V) (G : Graph V) :
    (2 : ℚ)^k * run P R k anyFailure f t G 0 ≤ G.card := by
  induction f generalizing t G with
  | zero => simp [run,anyFailure]
  | succ f ih =>
    by_cases go : running R G
    · have kp : (0 : ℚ) < 2^k := by positivity
      rw [mul_comm,← le_div_iff₀ kp]
      apply upper go 1 ((G.card-1 : ℚ)/2^k)
      · exact bounded _ 1 (by intro _ l;unfold anyFailure;split <;> simp) _ _ _ _ _ _
      · intro e m _
        rw [le_div_iff₀ kp,mul_comm]
        apply (ih _ _).trans
        rw [card_erase_of_mem m,Nat.cast_sub go.1,Nat.cast_one]
      · have x : (1 : ℚ) ≤ G.card := by exact_mod_cast go.1
        have h : 0 ≤ ((G.card : ℚ)-1)/2^k := div_nonneg (sub_nonneg.mpr x) kp.le
        have l := mul_nonneg (show 0 ≤ ((blocked G P).card : ℚ)^k by positivity) h
        apply le_trans (b := (samples k G).card * (((G.card : ℚ)-1)/2^k) +
          ((blocked G P).card : ℚ)^k) (by linarith)
        rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ kp,add_mul,div_mul_cancel₀ _ kp.ne']
        linarith [half S src rp go k]
    · simp [run,go,anyFailure]

omit src rp

/- Lower bound from forced edges over the first f attempts. -/
omit [Fintype V] in
theorem delay {d f : ℕ} (_h : 0 < d) (lo : d ≤ (blocked G P).card)
    (big : 2*R + f ≤ G.card) (hi : G.card ≤ 64*d) (t : Cost V) (j : ℕ) :
    (j : ℚ) + (f : ℚ)/64 ≤ run P R 1 count f t G j := by
  induction f generalizing t G j with
  | zero => simp [run,count]
  | succ f ih =>
    have go : running R G := ⟨by omega,by omega⟩
    apply lower go ((j : ℚ)+1+f/64) ((j : ℚ)+f/64)
    · simpa using ih lo (by omega) hi t (j+1)
    · intro e m p
      have b : blocked G P ⊆ blocked (G.erase e) P := by
        intro a r
        refine mem_blocked.mpr ⟨blocked_sub p r,fun z => (mem_blocked.mp r).2 ?_⟩
        have w := p.trans z
        exact ⟨erase_subset _ _,fun i u x =>
          liftReach (erase_subset_erase _ (erase_subset _ _)) (w.2 _ u x)⟩
      have s := card_erase_of_mem m
      exact ih (lo.trans (card_le_card b)) (by omega) (by omega) _ _
    · rw [samples_card,pow_one,pow_one,Nat.cast_succ]
      have e : (G.card : ℚ) ≤ 64*((blocked G P).card : ℚ) := by
        exact_mod_cast hi.trans (Nat.mul_le_mul_left _ lo)
      linarith

omit [DecidableEq V] [Fintype V] in
theorem one_step {A B : Finset V} (dis : Disjoint A B) {s v : V} (_m : s ∈ A)
    {H : Graph V} (sub : H ⊆ A ×ˢ B) (r : Reach H s v) : v = s ∨ (s,v) ∈ H := by
  induction r with
  | refl => exact .inl rfl
  | tail _ e ih =>
    rcases ih with rfl|t
    · exact .inr e
    · exact (disjoint_left.mp dis (mem_product.mp (sub e)).1 (mem_product.mp (sub t)).2).elim

/-- For arbitrarily large DAGs, even just the first d attempts have expected
failure count at least RP/512. The same DAG admits a reflexive counterinstance. -/
theorem worst {d : ℕ} (hd : 64 ≤ d) (n : Fintype.card V = 2*d) :
    ∃ (G P : Graph V) (s : V) (rank : V → ℕ),
      Ranked G rank ∧ G.card = 64*d ∧ P.card = d ∧
      (∀ p ∈ P, p.1 = s ∧ Reach G p.1 p.2) ∧
      d ≤ RP V d 1 ∧ RP V d 1 ≤ 8*d ∧
      (∀ t, (RP V d 1 : ℚ)/512 ≤ run P (RP V d 1) 1 count d t G 0) ∧
      d ≤ RP V 1 1 ∧ 2*RP V 1 1 < G.card ∧
      ∀ f t, run {(s,s)} (RP V 1 1) 1 count f t G 0 = 0 := by
  obtain ⟨B,_,b⟩ := exists_subset_card_eq
    (show d ≤ (univ : Finset V).card by rw [card_univ,n];omega)
  obtain ⟨A,x,a⟩ := exists_subset_card_eq
    (show 64 ≤ Bᶜ.card by rw [card_compl,n,b];omega)
  have dis : Disjoint A B := disjoint_left.mpr fun _ m => mem_compl.mp (x m)
  obtain ⟨s,m⟩ := card_pos.mp (show 0 < A.card by omega)
  let H := A ×ˢ B
  let Q := ({s} : Finset V) ×ˢ B
  have hc : H.card = 64*d := by simp [H,card_product,a,b]
  have qc : Q.card = d := by simp [Q,b]
  have sub : Q ⊆ H := fun p l =>
    mem_product.mpr ⟨(mem_singleton.mp (mem_product.mp l).1).symm ▸ m,(mem_product.mp l).2⟩
  have force : Q ⊆ blocked H Q := by
    rintro ⟨u,v⟩ l
    have r : Reach H u v := .tail .refl (sub l)
    refine mem_blocked.mpr ⟨sub l,fun z => ?_⟩
    rcases one_step dis (mem_product.mp (sub l)).1 (erase_subset _ _) (z.2 _ l r) with h|h
    · exact disjoint_left.mp dis (mem_product.mp (sub l)).1 (h ▸ (mem_product.mp l).2)
    · exact (mem_erase.mp h).1 rfl
  have lo : d ≤ (blocked H Q).card := qc ▸ card_le_card force
  have base := blocked_le H Q {s} (fun _ u => (mem_product.mp u).1)
  rw [qc,card_singleton] at base
  have cap (p : ℕ) (l : p ≤ d) : RP V p 1 ≤ 8*d := by
    apply (rp_one _ _).trans
    rw [n,mul_one]
    have sq := Nat.sqrt_le (2*d*p)
    have h : Nat.sqrt (2*d*p) ≤ 2*d := by nlinarith
    omega
  have reflex := rp_linear ({(s,s)} : Graph V) {s} (by simp) (by omega) (by simp)
  rw [card_singleton,card_singleton,n] at reflex
  have one := cap 1 (by omega)
  refine ⟨H,Q,s,fun v => if v ∈ B then 1 else 0,?_,hc,qc,?_,lo.trans base,
    cap _ le_rfl,?_,by omega,by omega,?_⟩
  · intro e g
    dsimp only
    rw [ite_eq_right (disjoint_left.mp dis (mem_product.mp g).1),
      ite_eq_left (mem_product.mp g).2]
    decide
  · intro p g
    exact ⟨mem_singleton.mp (mem_product.mp g).1,.tail .refl (sub g)⟩
  · intro t
    have up := cap d le_rfl
    have u : (RP V d 1 : ℚ) ≤ 8*d := by exact_mod_cast up
    apply le_trans _ (delay (R := RP V d 1) (f := d) (by omega) lo (by omega) hc.le t 0)
    rw [Nat.cast_zero]
    linarith
  · intro f t
    suffices z : ∀ (E : Graph V) (w : Cost V), run {(s,s)} (RP V 1 1) 1 count f w E 0 = 0 from z H t
    induction f with
    | zero => intros;simp [run,count]
    | succ f ih =>
      intro E w
      rw [run]
      split
      · have ok (y : Fin 1 → V × V) : ¬failed E {(s,s)} y := by
          intro j
          exact (mem_blocked.mp (j 0)).2 ⟨erase_subset _ _,by
            intro p e _
            rw [mem_singleton.mp e]
          ⟩
        simp [ok,ih]
      · simp [count]

omit [Fintype V] in
theorem constant_on_support (X : Reward V) (c : ℚ) (f : ℕ) (t : Cost V) (j : ℕ)
    (h : ∀ H, Seen P R k t G H → ∀ i, X H i = c) :
    run P R k X f t G j = c := by
  induction f generalizing t G j with
  | zero => exact h G .now j
  | succ f ih =>
    rw [run]
    split
    next go =>
      have pos : 0 < (samples k G).card := by rw [samples_card];exact Nat.pow_pos go.1
      rw [div_eq_iff (Nat.cast_pos.mpr pos).ne',mul_comm c,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun x m => ?_
      split
      next u => exact ih _ _ (fun _ r => h _ (.wait go m u r))
      next u => exact ih _ _ (fun _ r => h _ (.step go m u r))
    · exact h _ .now _

omit [Fintype V] in
theorem unit_mass (P G : Graph V) (R k f : ℕ) (t : Cost V) :
    run P R k (fun _ _ => 1) f t G 0 = 1 :=
  constant_on_support _ _ _ _ _ (by intros;rfl)

omit [Fintype V] in
theorem correct (P G : Graph V) (R k f : ℕ) (t : Cost V) :
    run P R k (fun H _ => if Preserves G H P ∧
      (¬running R H → H.card = 0 ∨ H.card < 2*R) then 0 else 1) f t G 0 = 0 :=
  constant_on_support _ _ _ _ _ (fun _ h _ => ite_eq_left (sound h))

include src rp in
theorem claim (c k f : ℕ) (t : Cost V) (G : Graph V)
    (width : (Fintype.card V)^(c+2) ≤ 2^k) :
    (Fintype.card V : ℚ)^c * run P R k anyFailure f t G 0 ≤ 1 := by
  have u := first S src rp k f t G
  have w := positive (P := P) (V := V) anyFailure
    (by intro _ _;unfold anyFailure;split <;> simp) R k f t G 0
  have a : (Fintype.card V : ℚ)^(c+2) ≤ 2^k := by exact_mod_cast width
  have b : (G.card : ℚ) ≤ (Fintype.card V : ℚ)^2 := by exact_mod_cast Thin.cap G
  have h := (mul_le_mul_of_nonneg_right a w).trans (u.trans b)
  by_cases e : Fintype.card V = 0
  · have z : run P R k anyFailure f t G 0 ≤ 0 := by
      have t' : (G.card : ℚ) ≤ 0 := by simpa [e] using b
      exact nonpos_of_mul_nonpos_right (u.trans t') (by positivity)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) z).trans zero_le_one
  have pos : (0 : ℚ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  rw [mul_one,← mul_assoc,← pow_add,add_comm 2]
  exact h

end
end ReachabilityPreservers.Retry
