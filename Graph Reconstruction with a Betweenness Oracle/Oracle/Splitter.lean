import Oracle.Boost

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V A B C : Type} {P : SimpleGraph V → Prop} {R : SimpleGraph V → A → Prop}
  {S : SimpleGraph V → B → Prop} {U : SimpleGraph V → C → Prop} {e d : ℚ}
  {k l D : ℕ} {X : Finset V} {r v : V} {G : SimpleGraph V}

theorem Solves.combine [Nonempty C] (a : Solves P R k e) (b : Solves P S l d)
    (hd : 0 ≤ d) (f : A → B → C) (h : ∀ G, P G → ∀ x y, R G x → S G y → U G (f x y)) :
    Solves P U (l+k) (d+e) := by
  apply a.next hd
  intro x _
  exact (b.restrict (fun _ p => p.1)).post (f x) fun G p y sy => h G p.1 x y p.2 sy

theorem Solves.batch [Nonempty A] (Y : Finset V) (F : SimpleGraph V → V → A → Prop)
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

def price (i D : ℕ) := rounds i * (4096*D) + 16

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

def Cut (G : SimpleGraph V) (D : ℕ) (r : V) (X : Finset V) (c : V × Finset V) :=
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
end Oracle
