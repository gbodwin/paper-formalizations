import OnlineReachabilityPreservers.HalfSixIntervalPairMatching

/-! A three-layer path packing and vertex cut from a single bipartite
matching. The two copies of an intermediate vertex are joined by a
diagonal edge. A cut pays for that vertex only if both copies are used. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset Sum
variable {I : Type*}

/-- Paths meeting the same position in different layers are allowed. -/
def Flow (L R : I → I → Prop) (K : Finset I) : Prop :=
  ∃ f g : K → I, Function.Injective f ∧ Function.Injective g ∧
    ∀ i : K, L (f i) i.val ∧ R i.val (g i)

def Cut (L R : I → I → Prop) (A B C : Finset I) : Prop :=
  ∀ ⦃x i y⦄, L x i → R i y → x ∈ A ∨ i ∈ B ∨ y ∈ C

def Step (L R : I → I → Prop) : I ⊕ I → I ⊕ I → Prop
  | inl x, inl i => L x i
  | inr i, inl j => i = j
  | inr i, inr y => R i y
  | inl _, inr _ => False

variable [Fintype I] [DecidableEq I] (L R : I → I → Prop)

noncomputable def arcs : Finset ((I ⊕ I) × (I ⊕ I)) := by
  classical
  exact univ.filter fun e => Step L R e.1 e.2

omit [DecidableEq I] in
theorem step_iff (x y : I ⊕ I) : (x,y) ∈ arcs L R ↔ Step L R x y := by
  classical
  simp [arcs]

theorem reduce_cut (S T : Finset (I ⊕ I))
    (hit : ∀ e ∈ arcs L R, e.1 ∈ S ∨ e.2 ∈ T) :
    Cut L R S.toLeft (S.toRight ∩ T.toLeft) T.toRight ∧
    S.toLeft.card + (S.toRight ∩ T.toLeft).card + T.toRight.card +
      Fintype.card I = S.card + T.card := by
  have same : S.toRight ∪ T.toLeft = univ := by
    refine eq_univ_of_forall fun i => ?_
    simpa only [mem_union,mem_toRight,mem_toLeft] using
      hit _ ((step_iff L R (inr i) (inl i)).mpr rfl)
  constructor
  · intro x i y l r
    simp only [mem_toLeft,mem_toRight,mem_inter]
    have a := hit _ ((step_iff L R (inl x) (inl i)).mpr l)
    have b := hit _ ((step_iff L R (inr i) (inr y)).mpr r)
    rcases a with h|h
    · exact Or.inl h
    rcases b with j|j
    · exact Or.inr (Or.inl ⟨j,h⟩)
    exact Or.inr (Or.inr j)
  have h := card_union_add_card_inter S.toRight T.toLeft
  rw [same,card_univ] at h
  have a := card_toLeft_add_card_toRight (u:=S)
  have b := card_toLeft_add_card_toRight (u:=T)
  omega

theorem reduce_matching (M) (ok : BipartitePairMatching (arcs L R) M) :
    ∃ K, Flow L R K ∧ M.card ≤ K.card + Fintype.card I := by
  classical
  let U := (M.image Prod.snd).toLeft
  let D := (M.image Prod.snd).toRight
  let V := univ.filter fun i => ∃ y, (inr i,inr y) ∈ M
  have cover (y : D) : ∃ i : V, (inr i.val,inr y.val) ∈ M := by
    obtain ⟨⟨x,b⟩,m,e⟩ := mem_image.mp (mem_toRight.mp y.property)
    change b = inr y.val at e
    subst b
    cases x with
    | inl x => exact False.elim ((step_iff L R _ _).mp (ok.1 m))
    | inr i => exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,y.val,m⟩⟩,m⟩
  choose h mh using cover
  have inj : Function.Injective h := by
    intro i j e
    have eq := ok.2.1 (mh i) (mh j) (congrArg (fun x : V => inr x.val) e)
    exact Subtype.ext (Sum.inr.inj (congrArg Prod.snd eq))
  have small : D.card ≤ V.card := by simpa using Fintype.card_le_of_injective h inj
  let K := U ∩ V
  have pair (i : K) : ∃ x y, (inl x,inl i.val) ∈ M ∧ (inr i.val,inr y) ∈ M := by
    obtain ⟨u,v⟩ := mem_inter.mp i.property
    obtain ⟨y,my⟩ := (mem_filter.mp v).2
    obtain ⟨⟨x,b⟩,m,e⟩ := mem_image.mp (mem_toLeft.mp u)
    change b = inl i.val at e
    subst b
    cases x with
    | inl x => exact ⟨x,y,m,my⟩
    | inr j =>
      have eq : j = i.val := (step_iff L R _ _).mp (ok.1 m)
      subst j
      have contra := congrArg Prod.snd (ok.2.1 m my rfl)
      cases contra
  choose f g mf mg using pair
  refine ⟨K,⟨f,g,?_,?_,fun i => ⟨(step_iff L R _ _).mp (ok.1 (mf i)),
    (step_iff L R _ _).mp (ok.1 (mg i))⟩⟩,?_⟩
  · intro i j e
    exact Subtype.ext (Sum.inl.inj (congrArg Prod.snd (ok.2.1 (mf i) (mf j) (congrArg Sum.inl e))))
  · intro i j e
    exact Subtype.ext (Sum.inr.inj (congrArg Prod.fst (ok.2.2 (mg i) (mg j) (congrArg Sum.inr e))))
  have total : U.card + D.card = M.card :=
    card_toLeft_add_card_toRight.trans (card_image_of_injOn ok.2.2)
  have eq := card_union_add_card_inter U V
  have cap := card_le_univ (U ∪ V)
  change M.card ≤ (U ∩ V).card + Fintype.card I
  omega

theorem duality :
    ∃ A B C K, Cut L R A B C ∧ Flow L R K ∧ A.card+B.card+C.card ≤ K.card := by
  obtain ⟨S,T,M,_,_,hits,matchM,eq⟩ := exists_bipartite_pair_cover_and_matching (arcs L R)
  obtain ⟨test,count⟩ := reduce_cut L R S T hits
  obtain ⟨K,paths,le⟩ := reduce_matching L R M matchM
  exact ⟨_,_,_,K,test,paths,by omega⟩

end OnlineReachabilityPreservers.Shoal
