import Oracle.WeightedMetric

namespace Oracle.Weighted
open SimpleGraph Finset Classical
noncomputable section
variable {V A B I : Type} {k l : ℕ} {P : Net V → Prop}
  {f : Net V → A} {g : Net V → B}

/-- An adaptive binary decision tree. The index bounds every transcript. -/
inductive Tree (V A : Type) : ℕ → Type
  | done {k : ℕ} (out : A) : Tree V A k
  | ask {k : ℕ} (x y z : V) (yes no : Tree V A k) : Tree V A (k+1)

def Tree.run (G : Net V) : {k : ℕ} → Tree V A k → A
  | _, .done a => a
  | _, .ask x y z t u => if Bet G x y z then t.run G else u.run G

def Learns (P : Net V → Prop) (f : Net V → A) (k : ℕ) :=
  ∃ t : Tree V A k, ∀ G, P G → t.run G = f G

theorem free (a : A) (h : ∀ G, P G → a = f G) : Learns P f k := ⟨.done a,h⟩

theorem Learns.restrict {Q : Net V → Prop} (h : Learns P f k)
    (imp : ∀ G, Q G → P G) : Learns Q f k := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun G p => ht G (imp G p)⟩

theorem Learns.weaken (h : Learns P f k) (le : k ≤ l) : Learns P f l := by
  obtain ⟨t,ht⟩ := h
  suffices ∀ {k l}, ∀ t : Tree V A k, k ≤ l → ∃ u : Tree V A l, ∀ G, u.run G = t.run G by
    obtain ⟨u,e⟩ := this t le
    exact ⟨u, fun G p => (e G).trans (ht G p)⟩
  intro k l t
  induction t generalizing l with
  | done a => exact fun _ => ⟨.done a, fun _ => rfl⟩
  | ask x y z t u it iu =>
    intro h
    cases l with
    | zero => omega
    | succ l =>
      obtain ⟨t',et⟩ := it (l := l) (by omega)
      obtain ⟨u',eu⟩ := iu (l := l) (by omega)
      exact ⟨.ask x y z t' u',fun G => by simp [Tree.run,et,eu]⟩

theorem Learns.next [Nonempty B] (h : Learns P f k)
    (cont : ∀ G, P G → Learns (fun H => P H ∧ f H = f G) g l) : Learns P g (l+k) := by
  obtain ⟨t,ht⟩ := h
  induction t generalizing P with
  | done a =>
    by_cases e : ∃ G, P G
    · obtain ⟨G,hG⟩ := e
      apply Learns.weaken (l := _ + _) _ (Nat.le_add_right l _)
      exact (cont G hG).restrict fun H hH => ⟨hH,(ht H hH).symm.trans (ht G hG)⟩
    · exact free (Classical.arbitrary B) (fun G hG => (e ⟨G,hG⟩).elim)
  | ask x y z t u it iu =>
    obtain ⟨tt,htt⟩ := it (P := fun G => P G ∧ Bet G x y z)
      (fun G hG => (cont G hG.1).restrict fun _ a => ⟨a.1.1,a.2⟩)
      (fun G hG => by simpa [Tree.run,hG.2] using ht G hG.1)
    obtain ⟨uu,huu⟩ := iu (P := fun G => P G ∧ ¬Bet G x y z)
      (fun G hG => (cont G hG.1).restrict fun _ a => ⟨a.1.1,a.2⟩)
      (fun G hG => by simpa [Tree.run,hG.2] using ht G hG.1)
    refine ⟨.ask x y z tt uu,fun G hG => ?_⟩
    by_cases e : Bet G x y z
    · simpa [Tree.run,e] using htt G ⟨hG,e⟩
    · simpa [Tree.run,e] using huu G ⟨hG,e⟩

theorem Learns.post [Nonempty B] (h : Learns P f k)
    (det : ∀ G, P G → ∀ H, P H → f H = f G → g G = g H) : Learns P g k := by
  simpa using h.next (g := g) (l := 0) fun G hG =>
    free (g G) fun H hH => det G hG H hH.1 hH.2

theorem one (r u v : V) : Learns P (fun G => Bet G r u v) 1 := by
  refine ⟨.ask r u v (.done True) (.done False),fun G _ => ?_⟩
  by_cases e : Bet G r u v <;> simp [Tree.run,e]

theorem batch [Nonempty A] (s : Finset I) (F : Net V → I → A)
    (h : ∀ i ∈ s, Learns P (fun G => F G i) k) :
    Learns P (fun G (i : ↥s) => F G i) (s.card * k) := by
  induction s using Finset.induction_on with
  | empty =>
    exact free (fun _ => Classical.arbitrary A) fun _ _ => funext fun i => (Finset.notMem_empty _ i.2).elim
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul]
    apply (h i (by simp)).next
    intro G _
    apply ((ih (fun j hj => h j (by simp [hj]))).restrict (Q := fun H => P H ∧ F H i = F G i)
      (fun _ a => a.1)).post
    intro H hH K hK eq
    funext j
    rcases Finset.mem_insert.mp j.2 with e | e
    · exact (congrArg (F H) e).trans ((hH.2.trans hK.2.symm).trans (congrArg (F K) e.symm))
    · exact (congrFun eq ⟨j,e⟩).symm

theorem allPairs [Fintype I] [Nonempty A] (F : Net V → I → I → A)
    (h : ∀ i j, Learns P (fun G => F G i j) k) :
    Learns P F (Fintype.card I ^ 2 * k) := by
  have a := batch (P := P) (k := k) (Finset.univ : Finset (I × I))
    (fun G ij => F G ij.1 ij.2) (fun i _ => h i.1 i.2)
  rw [Finset.card_univ,Fintype.card_prod,← sq] at a
  apply a.post
  intro G _ H _ e
  exact funext fun i => funext fun j => (congrFun e ⟨(i,j),Finset.mem_univ _⟩).symm

variable {V A B : Type} {k l : ℕ} {G : Net V}

/-- Finite randomized oracle programs. A draw is uniform, fresh and free. -/
inductive Program (V A : Type) : ℕ → Type
  | ret {k : ℕ} (a : A) : Program V A k
  | ask {k : ℕ} (x y z : V) (yes no : Program V A k) : Program V A (k+1)
  | draw {k : ℕ} (s : Finset V) (h : s.Nonempty) (f : V → Program V A k) : Program V A k

namespace Program
def E (G : Net V) (pay : A → ℚ) : {k : ℕ} → Program V A k → ℚ
  | _, .ret a => pay a
  | _, .ask x y z t u => if Bet G x y z then t.E G pay else u.E G pay
  | _, .draw s _ f => (∑ i ∈ s, (f i).E G pay) / s.card

def pad (m : ℕ) : {n : ℕ} → Program V B n → Program V B (m+n)
    | _, .ret a => .ret a
    | _, .ask x y z t u => .ask x y z (pad m t) (pad m u)
    | _, .draw s h g => .draw s h fun i => pad m (g i)

def bind (f : A → Program V B l) : {k : ℕ} → Program V A k → Program V B (l+k)
  | n, .ret a => Nat.add_comm n l ▸ pad n (f a)
  | _, .ask x y z t u => .ask x y z (t.bind f) (u.bind f)
  | _, .draw s h g => .draw s h fun i => (g i).bind f

@[simp] theorem E_pad (p : Program V A k) (m : ℕ) (f : A → ℚ) :
    (p.pad m).E G f = p.E G f := by
  induction p <;> simp_all [pad,E]

@[simp] theorem E_bind (p : Program V A k) (f : A → Program V B l) (g : B → ℚ) :
    (p.bind f).E G g = p.E G (fun x => (f x).E G g) := by
  induction p with
  | @ret n x =>
    simp only [bind,E]
    generalize_proofs h
    generalize l+n = m at h ⊢
    subst m
    simp
  | ask => simp_all [bind,E]
  | draw => simp_all [bind,E]

theorem mono (p : Program V A k) {f g : A → ℚ} (h : ∀ a, f a ≤ g a) :
    p.E G f ≤ p.E G g := by
  induction p with
  | ret a => exact h a
  | ask x y z t u it iu => simp only [E]; split <;> assumption
  | draw s ne t ih => exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => ih a) (by positivity)

@[simp] theorem const (p : Program V A k) (c : ℚ) : p.E G (fun _ => c) = c := by
  induction p with
  | ret => rfl
  | ask => simp_all [E]
  | draw s ne t ih =>
    have h : (s.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
    simp [E,ih,sum_const,nsmul_eq_mul,h]

theorem lin (p : Program V A k) (a b : ℚ) (f g : A → ℚ) :
    p.E G (fun x => a*f x+b*g x) = a*p.E G f + b*p.E G g := by
  induction p with
  | ret => rfl
  | ask => simp_all [E]; split <;> rfl
  | draw s ne t ih =>
    simp only [E,ih,sum_add_distrib,← mul_sum]
    ring

end Program
def Solves (P : Net V → Prop) (R : Net V → A → Prop) (k : ℕ) (e : ℚ) :=
  ∃ t : Program V A k, ∀ G, P G → t.E G (fun a => bit (¬R G a)) ≤ e

variable {P : Net V → Prop} {R : Net V → A → Prop}
  {S : Net V → B → Prop} {e d : ℚ}

theorem Solves.next [Nonempty B] (q : Solves P R k e) (hd : 0 ≤ d)
    (f : ∀ a, (∃ G, P G ∧ R G a) → Solves (fun H => P H ∧ R H a) S l d) :
    Solves P S (l+k) (d+e) := by
  obtain ⟨t,ht⟩ := q
  have each (a) : Solves (fun H => P H ∧ R H a) S l d := by
    by_cases h : ∃ G, P G ∧ R G a
    · exact f a h
    · exact ⟨.ret (Classical.arbitrary B),fun H p => (h ⟨H,p⟩).elim⟩
  choose u hu using each
  refine ⟨t.bind u,fun G p => ?_⟩
  rw [Program.E_bind]
  apply le_trans (b := t.E G (fun a => 1*d + 1*bit (¬R G a)))
  · apply Program.mono
    intro a
    by_cases h : R G a
    · simpa [h,bit] using hu a G ⟨p,h⟩
    · have l : (u a).E G (fun b => bit (¬S G b)) ≤ (u a).E G (fun _ => 1) :=
        (u a).mono fun _ => bit₁ _
      simp only [Program.const] at l
      simp [bit,h] at l ⊢
      linarith
  · rw [Program.lin,Program.const,one_mul,one_mul]
    exact add_le_add_right (ht G p) _


theorem Solves.weaken (h : Solves P R k e) (a : k ≤ l) (b : e ≤ d) : Solves P R l d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm]
  obtain ⟨t,ht⟩ := h
  exact ⟨t.pad m,fun G p => by rw [Program.E_pad]; exact (ht G p).trans b⟩

theorem Solves.restrict {Q : Net V → Prop} (h : Solves P R k e) (i : ∀ G, Q G → P G) :
    Solves Q R k e := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun G p => ht G (i G p)⟩

theorem Solves.post (q : Solves P R k e) (f : A → B)
    (h : ∀ G, P G → ∀ a, R G a → S G (f a)) : Solves P S k e := by
  obtain ⟨t,ht⟩ := q
  rw [← zero_add k]
  refine ⟨t.bind (fun a => .ret (k := 0) (f a)),fun G p => ?_⟩
  rw [Program.E_bind]
  apply le_trans _ (ht G p)
  apply Program.mono
  intro a
  by_cases r : R G a
  · simp [Program.E,bit,h G p a r,r]
  · exact (bit₁ _).trans (by simp [bit,r])

def Tree.prog : {k : ℕ} → Tree V A k → Program V A k
  | _, .done a => .ret a
  | _, .ask x y z t u => .ask x y z t.prog u.prog

theorem Tree.exactE (t : Tree V A k) (pay : A → ℚ) : t.prog.E G pay = pay (t.run G) := by
  induction t <;> simp_all [prog,Program.E,Tree.run]
  split <;> rfl

theorem Learns.solve {f : Net V → A} (q : Learns P f k)
    (h : ∀ G, P G → R G (f G)) : Solves P R k 0 := by
  obtain ⟨t,ht⟩ := q
  exact ⟨t.prog,fun G p => by rw [Tree.exactE,ht G p]; simp [bit,h G p]⟩

theorem Program.addE (t : Program V A k) (f g : A → ℚ) :
    t.E G (fun x => f x + g x) = t.E G f + t.E G g := by
  simpa using t.lin (G := G) 1 1 f g

theorem Program.scale (t : Program V A k) (r : ℚ) (f : A → ℚ) :
    t.E G (fun x => r*f x) = r*t.E G f := by
  simpa using t.lin (G := G) r 0 f f

end
end Oracle.Weighted
