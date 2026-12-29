import MLWAS.RealCap
namespace MLWAS.Original
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C S : Finset V} {d t i j : ℕ}

def catalogue (G : Graph V) (A : Family V) (S : Finset V) :=
  (S ×ˢ A).biUnion fun p =>
    ((Icc (base G p.1 p.2) (base G p.1 p.2+2*G.W)).filter fun d =>
      ∃ a ∈ p.2, Walk G G.E p.1 a d ∧ Short G p.1 a d).image fun d => (p,d)

def actual (G : Graph V) (A : Family V) (S : Finset V) (H : Edges V) :=
  (catalogue G A S).filter fun p => Near G H p.1.1 p.1.2 p.2

theorem mono (h : H ⊆ K) : actual G A S H ⊆ actual G A S K := by
  intro z hz
  obtain ⟨hs,a,ha,i,r,hi⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hs,a,ha,i,r.mono h,hi⟩
theorem new_slot (_p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (hx : x ∈ S) (hc : C ∈ A) (gain : Gain G H F x y d C) :
    ∃ k, ((x,C),k) ∈ actual G A S (H ∪ F) \ actual G A S H := by
  obtain ⟨a,ha,i,j,r,q,e,hn⟩ := gain
  have h : Short G x a i := by
    intro k w
    have := short _ (w.append (q.mono sub))
    omega
  refine ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,fun l => hn (mem_filter.mp l).2⟩⟩
  · exact mem_biUnion.mpr ⟨(x,C),mem_product.mpr ⟨hx,hc⟩,
      mem_image.mpr ⟨i,mem_filter.mpr ⟨by
        obtain ⟨l,u⟩ := offset sub ((_p.diam _ hc).mono _p.sub) short ha r q e
        exact mem_Icc.mpr ⟨l,u⟩,a,ha,r.mono sub,h⟩,rfl⟩⟩
  · exact ⟨a,ha,i,r.mono subset_union_right,le_rfl⟩

theorem charge (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (hx : x ∈ S) (hy : y ∈ S) :
    (value G A H F x y d).card ≤
      (actual G A S (H ∪ F) \ actual G A S H).card := by
  let T := actual G A S (H ∪ F) \ actual G A S H
  apply le_trans _ (card_image_le (s := T) (f := Prod.fst))
  apply card_le_card
  rintro ⟨u,C⟩ hz
  obtain ⟨hm,hg⟩ := mem_filter.mp hz
  have hc : C ∈ A := (mem_product.mp hm).2
  change (u = x ∧ _) ∨ (u = y ∧ _) at hg
  rcases hg with ⟨rfl,g⟩ | ⟨rfl,g⟩
  · obtain ⟨k,h⟩ := new_slot p sub short hx hc g
    exact mem_image.mpr ⟨_,h,rfl⟩
  · obtain ⟨k,h⟩ := new_slot p sub short.rev hy hc g
    exact mem_image.mpr ⟨_,h,rfl⟩


theorem bill (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (hx : x ∈ S) (hy : y ∈ S) :
    (buy G A H F x y d).card + (actual G A S H).card * (2*G.W+1) ≤
      H.card + (actual G A S (buy G A H F x y d)).card * (2*G.W+1) := by
  unfold buy
  split
  next h =>
    have c := h.trans (Nat.mul_le_mul_right _ (charge p sub short hx hy))
    have e := card_sdiff_add_card_eq_card
      (mono (G := G) (A := A) (S := S) (subset_union_left (s₁ := H) (s₂ := F)))
    have f := card_sdiff_add_card F H
    rw [union_comm] at f
    rw [← e,Nat.add_mul]
    omega
  exact le_rfl

theorem stage (p : Ready G A H) (hx : x ∈ S) (hy : y ∈ S) :
    (step G A H x y).card + (actual G A S H).card * (2*G.W+1) ≤
      H.card + (actual G A S (step G A H x y)).card * (2*G.W+1) := by
  unfold step
  split
  next h =>
    have e := (shortest h).choose_spec.choose_spec
    exact bill p e.1 e.2.2 hx hy
  exact le_rfl

theorem budget (p : Ready G A H) (l : List (V × V))
    (hs : ∀ a ∈ l, a.1 ∈ S ∧ a.2 ∈ S) :
    (run G A H l).card + (actual G A S H).card * (2*G.W+1) ≤
      H.card + (actual G A S (run G A H l)).card * (2*G.W+1) := by
  induction l generalizing H with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨hx,hy⟩ := hs _ (List.mem_cons_self ..)
    change x ∈ S at hx
    change y ∈ S at hy
    have b := stage p hx hy
    have c := ih (step_spec p hx hy).1.2.1 (fun _ h => hs _ (List.mem_cons_of_mem _ h))
    rw [run]
    omega

variable [Fintype V]

theorem tight (G : Graph V) (S : Finset V) (ht : 0 < t) :
    (construct G S ht).card ≤ Fintype.card V*(2*t+1) +
      (catalogue G (initial G ht) S).card * (2*G.W+1) := by
  have ph := (cluster G univ ht).choose_spec.choose_spec
  obtain ⟨sub,diam,miss⟩ := ph.valid
  have p : Ready G (initial G ht) (seed G ht) := ⟨sub,diam,fun a => miss a (mem_univ _)⟩
  have b := budget p (pairs S) (S := S) (fun _ h => mem_product.mp (mem_filter.mp (mem_toList.mp h)).1)
  have c : (seed G ht).card ≤ Fintype.card V*(2*t+1) := by
    have d := ph.count.2
    rw [card_univ] at d
    exact d.trans_eq (by ring)
  exact (Nat.le_add_right ..).trans (b.trans (Nat.add_le_add c
    (Nat.mul_le_mul_right _ (card_filter_le ..))))

theorem original_uniform (G : Graph V) (S : Finset V)
    (hw : 1 ≤ G.W) (hs : 1 ≤ S.card) (ht : 0 < printed G S)
    (h : ((catalogue G (initial G ht) S).card:ℝ) ≤ Fintype.card V*Real.sqrt S.card) :
    Spans G (construct G S ht) (2*G.W) S ∧
    ((construct G S ht).card:ℝ) ≤ 8*Fintype.card V*G.W*Real.sqrt S.card := by
  refine ⟨(construct_spec G S ht).1,?_⟩
  have w : (1:ℝ) ≤ G.W := by exact_mod_cast hw
  have a : 1 ≤ Real.sqrt S.card := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
  have r : Real.sqrt ((S.card:ℝ)*G.W) ≤ G.W*Real.sqrt S.card := by
    rw [Real.sqrt_mul (by positivity),mul_comm]
    have t : Real.sqrt G.W ≤ G.W := by
      nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ G.W),Real.sqrt_nonneg (G.W:ℝ)]
    exact mul_le_mul_of_nonneg_right t (by positivity)
  have hi : (printed G S:ℝ) ≤ 2*(G.W:ℝ)*Real.sqrt S.card :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt ((S.card:ℝ)*G.W))).le.trans
      (by nlinarith [one_le_mul_of_one_le_of_one_le w a])
  apply (Nat.cast_le.mpr (tight G S ht)).trans
  push_cast
  calc
    _ ≤ Fintype.card V*(5*(G.W:ℝ)*Real.sqrt S.card) +
      (Fintype.card V*Real.sqrt S.card)*(3*(G.W:ℝ)) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [one_le_mul_of_one_le_of_one_le w a]
        · exact mul_le_mul h (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

end
end MLWAS.Original
