import Inflate
namespace BH.Source
open BH.Sample Finset
open Classical
structure Layers where
  valid : Point → Prop
  edge : ℕ → Point → Point → Prop
  cost : ℕ → Point → Point → ℝ

def net (A : Layers) (m : ℕ) : Network Label := fun x y c =>
  y.1 = x.1+1 ∧ x.1 < m ∧ A.valid x.2 ∧ A.valid y.2 ∧
  A.edge x.1 x.2 y.2 ∧ c = A.cost x.1 x.2 y.2

def node (P : ℕ → Point) (i : ℕ) : Label := (i,P i)

def Segment (A : Layers) (m : ℕ) (x : Label) (P : ℕ → Point) (c : ℝ) : Prop :=
  x.1 ≤ m ∧ P x.1 = x.2 ∧ (∀ i, x.1 ≤ i → i ≤ m → A.valid (P i)) ∧
  (∀ i, x.1 ≤ i → i < m → A.edge i (P i) (P (i+1))) ∧
  c = ∑ i ∈ Ico x.1 m, A.cost i (P i) (P (i+1))

theorem net_up (A : Layers) (m : ℕ) : Increases (net A m) Prod.fst := fun _ _ _ h => h.1
theorem net_single (A : Layers) (m : ℕ) : Single (net A m) :=
  fun _ _ _ _ h h' => h.2.2.2.2.2.trans h'.2.2.2.2.2.symm
theorem sum_step {i m : ℕ} (hi : i < m) (f : ℕ → ℝ) :
    ∑ t ∈ Ico i m, f t = f i + ∑ t ∈ Ico (i+1) m, f t := by
  have e : Ico i m = insert i (Ico (i+1) m) := by
    ext t
    simp only [mem_insert,mem_Ico]
    omega
  rw [e,sum_insert (by simp)]

variable {A : Layers} {m l : ℕ} {x y : Label} {P : ℕ → Point} {c d : ℝ}

theorem prepend (r : Trip (net A m) x y c l) (seg : Segment A m y P d) :
    x.1+l = y.1 ∧ ∃ Q, Segment A m x Q (c+d) ∧ ∀ i ≥ y.1, Q i = P i := by
  induction r with
  | nil u => exact ⟨rfl,P,by simpa,fun _ _ => rfl⟩
  | @cons u v t a b n e _ ih =>
    obtain ⟨eq,Q,⟨_,atv,valid,edges,cost⟩,same⟩ := ih seg
    obtain ⟨h,lt,vu,_,link,price⟩ := e
    let F := fun i => if i = u.1 then u.2 else Q i
    have first : F u.1 = u.2 := by simp [F]
    have rest (i : ℕ) (hi : u.1 < i) : F i = Q i := by simp [F,hi.ne']
    have second : F (u.1+1) = v.2 := by rw [rest _ (by omega),← h,atv]
    refine ⟨by omega,F,⟨lt.le,first,?_,?_,?_⟩,fun i hi => (rest i (by omega)).trans (same i hi)⟩
    · intro i lo up
      rcases lo.eq_or_lt with rfl|ll
      · rw [first];exact vu
      rw [rest i ll]
      exact valid i (by omega) up
    · intro i lo up
      rcases lo.eq_or_lt with rfl|ll
      · rw [first,second];exact link
      rw [rest i ll,rest (i+1) (by omega)]
      exact edges i (by omega) up
    rw [add_assoc,cost,price,sum_step lt,first,second,h]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := (mem_Ico.mp hi).1
    rw [rest i (by omega),rest _ (by omega)]

theorem encode (seg : Segment A m (node P 0) P c) :
    Trip (net A m) (node P 0) (node P m) c m := by
  obtain ⟨_,_,valid,edge,eq⟩ := seg
  have go (i : ℕ) (hi : i ≤ m) : Trip (net A m) (node P i) (node P m)
      (∑ j ∈ Ico i m, A.cost j (P j) (P (j+1))) (m-i) := by
    induction hi using Nat.decreasingInduction with
    | self => simp only [Ico_self,sum_empty,Nat.sub_self];exact .nil _
    | of_succ i hi ih =>
      rw [show m-i = (m-(i+1))+1 by omega,sum_step hi]
      exact Trip.cons (y:=node P (i+1)) ⟨rfl,hi,valid _ (Nat.zero_le _) hi.le,valid _ (Nat.zero_le _) hi,
        edge _ (Nat.zero_le _) hi,rfl⟩ ih
  rw [eq]
  exact (Nat.sub_zero m) ▸ go 0 (Nat.zero_le _)

def Optimal (A : Layers) (m : ℕ) (P : ℕ → Point) (c : ℝ) :=
  Segment A m (node P 0) P c ∧ ∀ Q d, Segment A m (node P 0) Q d →
    Q m = P m → d ≤ c → c ≤ d ∧ ∀ i ≤ m, Q i = P i

theorem rigid_of_opt (good : Optimal A m P c) : Rigid (net A m) m (node P) := by
  have tailSeg : Segment A m (node P m) P 0 := by
    refine ⟨le_rfl,rfl,fun i _ hi => good.1.2.2.1 i (Nat.zero_le _) hi,?_,?_⟩
    · intro i l u; exact False.elim (not_lt_of_ge l u)
    simp [node]
  refine ⟨?_,c,⟨⟨_,encode good.1⟩,?_⟩,?_⟩
  · intro i hi
    exact ⟨_,rfl,hi,good.1.2.2.1 i (Nat.zero_le _) hi.le,
      good.1.2.2.1 (i+1) (Nat.zero_le _) hi,good.1.2.2.2.1 _ (Nat.zero_le _) hi,rfl⟩
  · intro d t r
    obtain ⟨_,Q,hq,e⟩ := prepend r tailSeg
    rw [add_zero] at hq
    exact (le_total c d).elim id (fun h => (good.2 Q d hq (e m le_rfl) h).1)
  intro u i j a b l r eq
  obtain ⟨hr,Q,hq,e⟩ := prepend r tailSeg
  obtain ⟨hl,S,hs,f⟩ := prepend l hq
  rw [add_zero,eq] at hs
  change u.1+j=m at hr
  change 0+i=u.1 at hl
  have it : i = u.1 := by omega
  have last : S m = P m := (f m (by omega)).trans (e m le_rfl)
  have same := (good.2 S c hs last le_rfl).2 u.1 (by omega)
  refine ⟨by omega,?_⟩
  rw [it]
  exact Prod.ext rfl (hq.2.1.symm.trans ((f _ le_rfl).symm.trans same))
end BH.Source
