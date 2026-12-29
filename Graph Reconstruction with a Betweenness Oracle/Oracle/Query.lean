import Oracle.Metric

namespace Oracle
open SimpleGraph Classical
noncomputable section
variable {V A B I : Type} {k l : ℕ} {P : SimpleGraph V → Prop}
  {f : SimpleGraph V → A} {g : SimpleGraph V → B}

/-- An adaptive binary decision tree. The index bounds every transcript. -/
inductive Tree (V A : Type) : ℕ → Type
  | done {k : ℕ} (out : A) : Tree V A k
  | ask {k : ℕ} (x y z : V) (yes no : Tree V A k) : Tree V A (k+1)

def Tree.run (G : SimpleGraph V) : {k : ℕ} → Tree V A k → A
  | _, .done a => a
  | _, .ask x y z t u => if Bet G x y z then t.run G else u.run G

def Learns (P : SimpleGraph V → Prop) (f : SimpleGraph V → A) (k : ℕ) :=
  ∃ t : Tree V A k, ∀ G, P G → t.run G = f G

theorem free (a : A) (h : ∀ G, P G → a = f G) : Learns P f k := ⟨.done a,h⟩

theorem Learns.restrict {Q : SimpleGraph V → Prop} (h : Learns P f k)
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

theorem batch [Nonempty A] (s : Finset I) (F : SimpleGraph V → I → A)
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

theorem allPairs [Fintype I] [Nonempty A] (F : SimpleGraph V → I → I → A)
    (h : ∀ i j, Learns P (fun G => F G i j) k) :
    Learns P F (Fintype.card I ^ 2 * k) := by
  have a := batch (P := P) (k := k) (Finset.univ : Finset (I × I))
    (fun G ij => F G ij.1 ij.2) (fun i _ => h i.1 i.2)
  rw [Finset.card_univ,Fintype.card_prod,← sq] at a
  apply a.post
  intro G _ H _ e
  exact funext fun i => funext fun j => (congrFun e ⟨(i,j),Finset.mem_univ _⟩).symm

end
end Oracle
