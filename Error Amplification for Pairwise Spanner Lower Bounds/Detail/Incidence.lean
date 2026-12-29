import Detail.Double
import Extension.Tokens
open SimpleGraph Finset Amplification
open scoped Classical
namespace Detail
noncomputable section
variable {V : Type}

def endpoint (left : Bool) (p : V × V) := if left then p.1 else p.2
def sheet (G : SimpleGraph V) (left : Bool) (p : V × V) (i : Fin 2) :=
  (endpoint left (pair G (p,i))).2

lemma basepoint (G : SimpleGraph V) (left : Bool) (p : V × V) (i : Fin 2) :
    (endpoint left (pair G (p,i))).1 = endpoint left p := by
  cases left
  · rfl
  · exact pair_fst G (p,i)

lemma permutes (G : SimpleGraph V) (left : Bool) (p : V × V) :
    Function.Bijective (sheet G left p) := by
  apply (Finite.surjective_iff_bijective).mp
  intro b
  cases left
  · exact ⟨b,rfl⟩
  · obtain ⟨i,h⟩ := twist_onto p.1 (Double.tag G p.2 p.1).2 b
    exact ⟨i,congrArg Prod.snd h⟩

/-- Participation is preserved for each endpoint role separately. -/
theorem participation (G : SimpleGraph V) (P : Finset (V × V))
    (left : Bool) (x : V) (c : Fin 2) :
    ((demands G P).filter (fun p => endpoint left p = (x,c))).card =
      (P.filter (fun p => endpoint left p = x)).card := by
  choose index hi using fun p => (permutes G left p).2 c
  symm
  apply card_bij (fun p _ => pair G (p,index p))
  · intro p h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_product.mpr ⟨hp,mem_univ _⟩),
      Prod.ext ((basepoint ..).trans he) (hi p)⟩
  · intro p _ q _ e
    exact congrArg Prod.fst (pair_inj G e)
  · intro r h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    obtain ⟨⟨p,i⟩,hp,rfl⟩ := mem_image.mp hr
    have eq : endpoint left p = x := (basepoint G left p i).symm.trans (congrArg Prod.fst he)
    have e : index p = i := (permutes G left p).1 ((hi p).trans (congrArg Prod.snd he).symm)
    exact ⟨p,mem_filter.mpr ⟨(mem_product.mp hp).1,eq⟩,by rw [e]⟩

/-- Even when the output pair map merges tokens, the first choice gives
a multiplicity cap. Here first reads the changed coordinate of a final tuple. -/
theorem distinct_bounds {U W Y Z : Type} [Fintype U] [Fintype Z]
    {α k : ℕ} (_ha : 0 < α) (start : Z → U) (finish : Z → W) (first : W → Y)
    (out : U → Finset Y)
    (degree : ∀ x, α ≤ (out x).card)
    (legal : ∀ z, first (finish z) ∈ out (start z))
    (mass : ∀ x, (univ.filter (fun z => start z = x)).card = 2^k*α)
    (even : ∀ x, ∀ i ∈ out x, ∀ j ∈ out x,
      (univ.filter (fun z => start z = x ∧ first (finish z) = i)).card ≤
      (univ.filter (fun z => start z = x ∧ first (finish z) = j)).card + 1) :
    let Q := univ.image fun z => (start z,finish z)
    α*Fintype.card U ≤ Q.card ∧ Q.card ≤ 2^k*(α*Fintype.card U) := by
  intro Q
  have total := sum_card_fiberwise_eq_card_filter univ univ start
  simp only [mass,sum_const,card_univ,smul_eq_mul,mem_univ,filter_true] at total
  have ht : (univ : Finset Z).card = 2^k*(α*Fintype.card U) := by
    rw [card_univ,← total]; ring
  refine ⟨?_,card_image_le.trans_eq ht⟩
  let pairOf (z : Z) := (start z,finish z)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
  rw [← ht]
  apply card_le_mul_card_image (f := pairOf)
  rintro ⟨x,y⟩ h
  obtain ⟨z,_,e⟩ := mem_image.mp h
  change (start z,finish z) = (x,y) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  let s := univ.filter fun a => start a = start z
  let size (j : Y) := (univ.filter (fun a => start a = start z ∧ first (finish a) = j)).card
  have sum : ∑ j ∈ out (start z), size j ≤ 2^k*α := by
    have t := sum_card_fiberwise_eq_card_filter s (out (start z)) (fun a => first (finish a))
    have ub := t.trans_le (card_le_card (filter_subset _ _))
    simpa only [s,filter_filter,mass,size] using ub
  have cap : size (first (finish z)) ≤ 2^k := by
    by_contra! bad
    have low : ∑ _ ∈ out (start z), 2^k < ∑ j ∈ out (start z), size j := by
      apply sum_lt_sum _ ⟨_,legal z,bad⟩
      intro j hj
      have le : size (first (finish z)) ≤ size j + 1 := even _ _ (legal z) j hj
      omega
    rw [sum_const,smul_eq_mul,mul_comm] at low
    exact ((Nat.mul_le_mul_left _ (degree (start z))).trans_lt low).not_ge sum
  apply le_trans _ cap
  apply card_le_card
  intro a h
  obtain ⟨ha,hp⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ha,congrArg Prod.fst hp,congrArg first (congrArg Prod.snd hp)⟩
end
end Detail
