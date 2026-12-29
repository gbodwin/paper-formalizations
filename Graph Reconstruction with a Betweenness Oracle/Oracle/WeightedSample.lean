import Oracle.WeightedSplit
import Oracle.WeightedProgram

namespace Oracle.Weighted
open SimpleGraph Finset Classical
noncomputable section
variable {V A B : Type} {k : ℕ} {G : Net V} {X : Finset V} {r v : V}

def Program.map (f : A → B) : {k : ℕ} → Program V A k → Program V B k
  | _, .ret x => .ret (f x)
  | _, .ask x y z t u => .ask x y z (t.map f) (u.map f)
  | _, .draw s h g => .draw s h fun x => (g x).map f

@[simp] theorem Program.mapE (t : Program V A k) (f : A → B) (g : B → ℚ) :
    (t.map f).E G g = t.E G (fun a => g (f a)) := by
  induction t <;> simp_all [Program.E,map]

def coin (h : X.Nonempty) (r v : V) : Program V ℚ 1 :=
  .draw X h fun z => .ask r v z (.ret 1) (.ret 0)

def rate (G : Net V) (r : V) (X : Finset V) (v : V) : ℚ :=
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
def Good (G : Net V) (D : ℕ) (r : V) (X : Finset V) (v : V) (b : Prop) :=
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

variable {V : Type} {G : Net V} {X : Finset V} {r v : V} {k D : ℕ}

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

variable {V A B C : Type} {P : Net V → Prop} {R : Net V → A → Prop}
  {S : Net V → B → Prop} {U : Net V → C → Prop} {e d : ℚ}
  {k l D : ℕ} {X : Finset V} {r v : V} {G : Net V}

theorem Solves.combine [Nonempty C] (a : Solves P R k e) (b : Solves P S l d)
    (hd : 0 ≤ d) (f : A → B → C) (h : ∀ G, P G → ∀ x y, R G x → S G y → U G (f x y)) :
    Solves P U (l+k) (d+e) := by
  apply a.next hd
  intro x _
  exact (b.restrict (fun _ p => p.1)).post (f x) fun G p y sy => h G p.1 x y p.2 sy

theorem Solves.batch [Nonempty A] (Y : Finset V) (F : Net V → V → A → Prop)
    (he : 0 ≤ e) (h : ∀ i ∈ Y, Solves P (fun G => F G i) k e) :
    Solves P (fun G (f : V → A) => ∀ i ∈ Y, F G i (f i)) (Y.card*k) (Y.card*e) := by
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨.ret (fun _ => Classical.arbitrary A),fun G _ => ?_⟩
    simp [Program.E,bit]
  | @insert i Y hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (h i (by simp)).combine (ih (fun j hj => h j (mem_insert_of_mem hj)))
      (by positivity) (fun a f j => if j = i then a else f j)
    intro G _ a f ha hf j hj
    by_cases eq : j = i
    · subst j; simpa using ha
    · simpa [eq] using hf j ((mem_insert.mp hj).resolve_left eq)

theorem split_of_strong (h : v ∈ X) (lo : X.card ≤ 3*D*(desc G r X v).card)
    (hi : 3*(desc G r X v).card ≤ X.card+2) : Split G D r X v := by
  have := card_pos.mpr (show X.Nonempty from ⟨v,h⟩)
  exact ⟨h,by nlinarith,by omega⟩

theorem exact_test (X : Finset V) (r v : V) (hv : v ∈ X) (D : ℕ) :
    Solves (fun G => Star G r X) (fun G => Good G D r X v) X.card 0 := by
  have q := batch (P := fun G => Star G r X) X (fun G z => Bet G r v z)
    (k := 1) (fun z _ => one r v z)
  rw [mul_one] at q
  have h : Learns (fun G => Star G r X) (fun G => Split G D r X v) X.card := by
    apply q.post
    intro G _ H _ e
    have eq : desc H r X v = desc G r X v := by
      ext z
      simp only [mem_desc]
      exact and_congr_right fun hz => iff_of_eq (congrFun e ⟨z,hz⟩)
    rw [Split,Split,eq]
  exact h.solve fun _ _ => ⟨id,fun a => split_of_strong hv a.1 a.2⟩

theorem lemma15 [Nonempty V] (X : Finset V) (r : V) (hd : 0 < D) (i : ℕ) :
    Solves (fun G => Star G r X ∧ Bound G D) (fun G => Split G D r X)
      (X.card * price i D) (X.card * err i) := by
  have test (v) (hv : v ∈ X) :
      Solves (fun G => Star G r X ∧ Bound G D) (fun G => Good G D r X v) (price i D) (err i) := by
    by_cases h : 16 ≤ X.card
    · exact ((boosted X r v hd h hv i).restrict (fun _ p => p.1)).weaken
        (Nat.le_add_right _ _) le_rfl
    · exact ((exact_test X r v hv D).restrict (fun _ p => p.1)).weaken
        (by unfold price; omega) (err_pos i).le
  let pick (f : V → Prop) := if h : ∃ s ∈ X, f s then h.choose else r
  apply (Solves.batch X (fun G v => Good G D r X v) (err_pos i).le test).post pick
  intro G p f ok
  obtain ⟨s,hs,lo,hi⟩ := lemma13 p.1 p.2 hd
  have h : ∃ s ∈ X, f s := ⟨s,hs,(ok s hs).2 ⟨lo,hi⟩⟩
  simp only [pick,dite_eq_left h]
  exact (ok _ h.choose_spec.1).1 h.choose_spec.2

def Cut (G : Net V) (D : ℕ) (r : V) (X : Finset V) (c : V × Finset V) :=
  Split G D r X c.1 ∧ c.2 = desc G r X c.1

theorem cut [Nonempty V] (X : Finset V) (r : V) (hd : 0 < D) (i : ℕ) :
    Solves (fun G => Star G r X ∧ Bound G D) (fun G => Cut G D r X)
      (X.card + X.card * price i D) (X.card * err i) := by
  rw [← zero_add ((X.card:ℚ) * err i)]
  apply (lemma15 X r hd i).next le_rfl
  intro s _
  have q := batch (P := fun G => (Star G r X ∧ Bound G D) ∧ Split G D r X s)
    X (fun G z => Bet G r s z) (k := 1) (fun z _ => one r s z)
  rw [mul_one] at q
  apply Learns.solve (f := fun G => (s,desc G r X s)) _ (fun _ p => ⟨p.2,rfl⟩)
  apply q.post
  intro G _ H _ e
  congr 1
  ext z
  simp only [mem_desc]
  exact and_congr_right fun hz => iff_of_eq (congrFun e ⟨z,hz⟩).symm

end
end Oracle.Weighted
