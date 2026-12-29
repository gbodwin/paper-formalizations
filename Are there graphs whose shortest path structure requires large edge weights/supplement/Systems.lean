import Models
import Split

noncomputable section
set_option autoImplicit false
namespace BBW.Extra
open Classical
variable {V : Type} {E F : V → V → Prop} {g h : Weight V} {x y : V}

/-- Inclusion of sets of shortest vertex sequences, indexed by endpoints.
The graphs may have different edge sets. -/
def Includes (E F : V → V → Prop) (g h : Weight V) :=
  ∀ ⦃x y⦄ (p : Path E x y), Shortest g p →
    ∃ q : Path F x y, Shortest h q ∧ p.val.nodes = q.val.nodes

theorem subsystem : Preserves E g h ↔ Includes E E h g := by
  constructor
  · exact fun h _ _ p s => ⟨p,h p s,rfl⟩
  intro sub i j p sp
  obtain ⟨q,sq,e⟩ := sub p sp
  have eq : p = q := Subtype.ext (Walk.ext _ _ e)
  exact eq.symm ▸ sq

theorem full : (Includes E E g h ∧ Includes E E h g) ↔
    Preserves E h g ∧ Preserves E g h := and_congr subsystem.symm subsystem.symm

theorem singleton [Fintype V] (unique : ∀ ⦃u v⦄ (p q : Path E u v),
    Shortest g p → Shortest g q → p = q) (s : Preserves E g h) : Includes E E g h := by
  intro i j p hp
  obtain ⟨q,hq⟩ := shortest_exists h p
  exact ⟨q,hq,by rw [unique p q hp (s q hq)]⟩

theorem copyCost {w : Weight V} (eq : ∀ ⦃a b⦄, F a b → w a b = h a b)
    (p : Walk E x y) (q : Walk F x y) (same : p.nodes = q.nodes) : p.cost w = q.cost h := by
  induction p with
  | nil a =>
    cases q with
    | nil => rfl
    | cons _ r => cases r <;> simp [Walk.nodes] at same
  | @cons a b z e r ih =>
    cases q with
    | nil => cases r <;> simp [Walk.nodes] at same
    | @cons _ u _ f s =>
      have t := (List.cons.inj same).2
      have beq : b = u := by cases r <;> cases s <;> exact (List.cons.inj t).1
      subst u
      rw [Walk.cost,Walk.cost,eq f,ih s t]

theorem liftOrPay {w : Weight V} {B : ℝ} (pos : Positive E w)
    (eq : ∀ ⦃a b⦄, F a b → w a b = h a b)
    (pay : ∀ ⦃a b⦄, ¬ F a b → w a b = B) (p : Walk E x y) :
    B ≤ p.cost w ∨ ∃ q : Walk F x y, q.nodes = p.nodes ∧ q.cost h = p.cost w := by
  induction p with
  | nil => exact Or.inr ⟨.nil _,rfl,rfl⟩
  | @cons i j k e r ih =>
    rw [Walk.cost]
    by_cases f : F i j
    · rcases ih with l|⟨q,n,c⟩
      · exact Or.inl (l.trans (le_add_of_nonneg_left (pos e).le))
      exact Or.inr ⟨.cons f q,by simp [Walk.nodes,n],by rw [Walk.cost,c,eq f]⟩
    left
    rw [pay f]
    exact le_add_of_nonneg_right (r.nonneg pos)

theorem costMax {M : ℝ} (pm : 0 ≤ M) (hi : Greatest F h M) (p : Walk F x y) :
    p.cost h ≤ (p.nodes.length:ℝ)*M := by
  induction p with
  | nil => simpa [Walk.cost,Walk.nodes] using pm
  | cons e q ih =>
    simp only [Walk.cost,Walk.nodes,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [hi.2 e]

variable [Fintype V]
theorem completeSupport {z : ℝ} (ar : Aspect F h z) (s : Includes E F g h) :
    ∃ w : Weight V, Positive E w ∧ Preserves E w g ∧
      ∀ t, Aspect E w t → t ≤ ((Fintype.card V:ℝ)+1)*z := by
  obtain ⟨ph,m,M,lo,hi,rfl⟩ := ar
  obtain ⟨a,b,e,rfl⟩ := lo.1
  have pm := ph e
  have lm := hi.2 e
  have pM := pm.trans_le lm
  let B := ((Fintype.card V:ℝ)+1)*M
  have bm : M ≤ B := le_mul_of_one_le_left pM.le (by simp)
  let w : Weight V := fun i j => if F i j then h i j else B
  have eq : ∀ ⦃i j⦄, F i j → w i j = h i j := fun _ _ f => by simp [w,f]
  have pay : ∀ ⦃i j⦄, ¬ F i j → w i j = B := fun _ _ f => by simp [w,f]
  have rng (i j) : h a b ≤ w i j ∧ w i j ≤ B := by
    by_cases f : F i j
    · rw [eq f]; exact ⟨lo.2 f,(hi.2 f).trans bm⟩
    rw [pay f]; exact ⟨lm.trans bm,le_rfl⟩
  have pw : Positive E w := fun i j _ => pm.trans_le (rng i j).1
  refine ⟨w,pw,?_,?_⟩
  · intro i j p sp t
    obtain ⟨q,sq,n⟩ := s p sp
    rw [copyCost eq _ _ n]
    rcases liftOrPay pw eq pay t.val with l|⟨r,nr,cr⟩
    · refine (costMax pM.le hi q.val).trans (le_trans ?_ l)
      exact mul_le_mul_of_nonneg_right (by
        have h1 : (q.val.nodes.length:ℝ) ≤ Fintype.card V := by
          exact_mod_cast q.property.length_le_card
        linarith) pM.le
    · rw [← cr]
      exact sq ⟨r,by rw [nr]; exact t.property⟩
  · rintro t ⟨_,l,H,⟨⟨u,v,_,rfl⟩,_⟩,⟨⟨i,j,_,rfl⟩,_⟩,rfl⟩
    rw [← mul_div_assoc]
    exact div_le_div₀ (pM.le.trans bm) (rng i j).2 pm (rng u v).1

theorem differentSupports {n : ℕ} {und : Bool} {z : ℝ} (w : WeakLower n 1 z und) :
    ∃ (W : Type) (f : Fintype W) (E : W → W → Prop) (g : Weight W),
      @Fintype.card W f = n ∧ (und = true → SymmetricGraph E g) ∧ Positive E g ∧
      ∀ F h t, Includes E F g h → Aspect F h t → z ≤ ((n:ℝ)+1)*t := by
  obtain ⟨W,f,E,g,num,sym,pg,force⟩ := w
  refine ⟨W,f,E,g,num,sym,pg,?_⟩
  intro F h t inc ar
  obtain ⟨k,pk,ps,b⟩ := completeSupport ar inc
  obtain ⟨v,av,le⟩ := force _ pk (fromAll ps)
  rw [← num]
  exact le.trans (b v av)

theorem pointwise (N : ℕ) :
    Fintype.card (Split.T N) = (N+1)*3 ∧ Positive (@Cycles.Directed.D N) (Split.W Split.fast) ∧
    Preserves (@Cycles.Directed.D N) (Split.W Split.fast) (Split.W Split.slow) ∧
    Aspect (@Cycles.Directed.D N) (Split.W Split.slow) ((N:ℝ)+1) ∧
    ∀ F h t, Includes (@Cycles.Directed.D N) F (Split.W Split.fast) h →
      Aspect F h t → (2:ℝ)^N ≤ (((N:ℝ)+1)*3+1)*t := by
  obtain ⟨card,pg,p,a,force⟩ := Split.separation N
  refine ⟨card,pg,p,a,?_⟩
  intro F h t inc ar
  obtain ⟨k,pk,ps,b⟩ := completeSupport ar inc
  obtain ⟨v,av,le⟩ := force _ pk ps
  have l := le.trans (b v av)
  rw [card] at l
  push_cast at l
  exact l
end BBW.Extra
