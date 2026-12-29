import LocalError.Preserver

/-! Positive-path repair of the poor lightness family at v2 L900–908.
There are m+1 vertices per side. Each internal step weighs one, each cross edge weighs n. -/
noncomputable section
namespace LocalError.BadLight
open SimpleGraph Finset Network
abbrev V (m : ℕ) := Bool × Fin (m+1)
abbrev Edges (m : ℕ) := Finset (Sym2 (V m))
variable {m d : ℕ}

def net (m : ℕ) : Network (V m) where
  G := ⟨fun x y => x.1 ≠ y.1 ∨ x.2.val+1 = y.2.val ∨ y.2.val+1 = x.2.val,
    ⟨by intro x y h;rcases h with h|h|h; exact .inl (Ne.symm h);exact .inr (.inr h);exact .inr (.inl h)⟩,
    ⟨by intro x; simp⟩⟩
  w := Sym2.lift ⟨fun x y => if x.1 = y.1 then 1 else 2*((m:ℝ)+1),by
    intro x y; simp only [eq_comm (a := x.1)]⟩
  pos := by
    intro e
    induction e using Sym2.ind with
    | _ x y => rw [Sym2.lift_mk]; dsimp; split <;> positivity

theorem wt (x y : V m) : (net m).w s(x,y) =
    if x.1 = y.1 then 1 else 2*((m:ℝ)+1) := rfl

def spine (m : ℕ) (b : Bool) : Edges m :=
  univ.image fun i : Fin m => s((b,i.castSucc),(b,i.succ))

def span (m : ℕ) : Edges m := insert s((false,0),(true,0)) (spine m false ∪ spine m true)

theorem spine_valid (b : Bool) : (net m).Valid (spine m b) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact (net m).G.mem_edgeSet.mpr (.inr (.inl rfl))

theorem spine_cost (b : Bool) : (net m).weight (spine m b) ≤ m := by
  have hc : (spine m b).card ≤ m := card_image_le.trans (by simp)
  have hw : ∀ e ∈ spine m b, (net m).w e ≤ 1 := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    simp [wt]
  apply (sum_le_card_nsmul _ _ _ hw).trans
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem to_zero (b : Bool) (i : Fin (m+1)) :
    ∃ p : (net m).G.Walk (b,i) (b,0), Uses (span m) p := by
  induction i using Fin.induction with
  | zero => exact ⟨.nil,by simp [Uses]⟩
  | succ i ih =>
    obtain ⟨p,hp⟩ := ih
    have ht : s((b,i.castSucc),(b,i.succ)) ∈ spine m b := mem_image_of_mem _ (mem_univ i)
    have he : s((b,i.succ),(b,i.castSucc)) ∈ span m := by
      rw [Sym2.eq_swap]
      exact mem_insert_of_mem (mem_union.mpr (by cases b;exact .inl ht;exact .inr ht))
    refine ⟨.cons (.inr (.inr rfl)) p,?_⟩
    intro e h
    rcases List.mem_cons.mp h with rfl|h'
    · exact he
    exact hp _ h'

theorem span_ok (m : ℕ) : (net m).Valid (span m) ∧ (net m).Connected (span m) ∧
    (net m).weight (span m) ≤ 4*((m:ℝ)+1)-2 := by
  have a : (net m).G.Adj (false,0) (true,0) := .inl (by simp)
  have he : s((false,0),(true,0)) ∈ span m := mem_insert_self _ _
  refine ⟨?_,?_,?_⟩
  · intro e h
    rcases mem_insert.mp h with rfl|h'
    · exact (net m).G.mem_edgeSet.mpr a
    exact ((spine_valid false).union (spine_valid true)) e h'
  · rintro ⟨b,i⟩ ⟨c,j⟩
    obtain ⟨p,hp⟩ := to_zero b i
    obtain ⟨q,hq⟩ := to_zero c j
    have h : ∃ r, (net m).Route (span m) (b,0) (c,0) r := by
      cases b <;> cases c
      · exact ⟨_,Network.refl _⟩
      · exact ⟨_,step a he⟩
      · exact ⟨_,(step a he).symm⟩
      · exact ⟨_,Network.refl _⟩
    obtain ⟨_,h⟩ := h
    have P : (net m).Route (span m) (b,i) (b,0) ((net m).cost p) := ⟨p,hp,le_rfl⟩
    have Q : (net m).Route (span m) (c,j) (c,0) ((net m).cost q) := ⟨q,hq,le_rfl⟩
    obtain ⟨w,hw,_⟩ := (P.trans h).trans Q.symm
    exact ⟨w,hw⟩
  · unfold span
    rw [← singleton_union]
    apply ((net m).weight_union _ _).trans
    have hc := ((net m).weight_union (spine m false) (spine m true)).trans
      (add_le_add (spine_cost _) (spine_cost _))
    rw [show (net m).weight {s((false,0),(true,0))} = 2*((m:ℝ)+1) by simp [weight,wt]]
    linarith

theorem span_min {T : Edges m} (ht : (net m).Connected T) :
    4*((m:ℝ)+1)-2 ≤ (net m).weight T := by
  obtain ⟨x,hx,y,hy,hxy⟩ := ht.cross {x | x.1 = false}
    (x := (false,0)) (y := (true,0)) rfl (by simp)
  have hw : (net m).w s(x,y) = 2*((m:ℝ)+1) :=
    (wt x y).trans (by simp [show x.1 ≠ y.1 from fun h => hy (h.symm.trans hx)])
  have hl := ht.card_lower
  simp [V] at hl
  have he := card_erase_add_one hxy
  have hct : 2*(m:ℝ) ≤ ((T.erase s(x,y)).card : ℝ) := by
    exact_mod_cast (show 2*m ≤ (T.erase s(x,y)).card by omega)
  have hc : ∀ e : Sym2 (V m), 1 ≤ (net m).w e := by
    intro e
    induction e using Sym2.ind with
    | _ u v => rw [wt];split <;> linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have h1 := sum_le_sum (s := T.erase s(x,y)) (fun e _ => hc e)
  rw [sum_const,nsmul_eq_mul,mul_one] at h1
  unfold weight
  rw [← sum_erase_add _ _ hxy,hw]
  linarith

def row (H : Edges m) (i : Fin (m+1)) : Finset (Fin (m+1)) :=
  univ.filter fun j => s((false,i),(true,j)) ∈ H

theorem row_count {H : Edges m} (L : (net m).Light d H) (hd : d ≤ m+1) (i : Fin (m+1)) :
    d ≤ (row H i).card + 2 := by
  by_cases h : ∀ j : Fin (m+1), s((false,i),(true,j)) ∈ H
  · have eq : row H i = univ := by ext; simp [row,h]
    rw [eq,card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨A,hA,ha⟩ := L (false,i) (true,j) (.inl (by simp)) hj
  let P := fun x : V m => x.1 = false
  have hl : (A.filter P).card ≤ 2 := by
    rw [← Fintype.card_bool,← card_univ]
    apply card_le_card_of_injOn (fun x : V m => decide (x.2.val < i.val)) (fun _ _ => mem_univ _)
    rintro ⟨b,u⟩ hu ⟨c,v⟩ hv he
    obtain ⟨hu,hb⟩ := mem_filter.mp hu
    obtain ⟨hv,hc⟩ := mem_filter.mp hv
    change b = false at hb
    change c = false at hc
    subst b c
    have adj (w : Fin (m+1)) (hw : (false,w) ∈ A) : i.val+1 = w.val ∨ w.val+1 = i.val :=
      (ha _ hw).1.resolve_left (by simp)
    have au := adj u hu
    have av := adj v hv
    simp at he
    have : u = v := Fin.ext (by omega)
    rw [this]
  have hr : (A.filter fun x => ¬ P x).card ≤ (row H i).card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨b,u⟩ hu
      obtain ⟨hu,hb⟩ := mem_filter.mp hu
      cases b
      · exact (hb rfl).elim
      exact mem_filter.mpr ⟨mem_univ _,(ha _ hu).2.1⟩
    rintro ⟨b,u⟩ hu ⟨c,v⟩ hv he
    have hb := (mem_filter.mp hu).2
    have hc := (mem_filter.mp hv).2
    simp [P] at hb hc he
    simp [hb,hc,he]
  have := card_filter_add_card_filter_not (s := A) P
  omega

def strip (H : Edges m) (i : Fin (m+1)) : Edges m :=
  (row H i).image fun j => s((false,i),(true,j))

theorem many_heavy {H : Edges m} (L : (net m).Light d H) (hd : d ≤ m+1) :
    ((m:ℝ)+1)*((d:ℝ)-2)*(2*((m:ℝ)+1)) ≤ (net m).weight H := by
  have sub : univ.biUnion (strip H) ⊆ H := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have disj : (↑(univ : Finset (Fin (m+1))) : Set _).PairwiseDisjoint (strip H) := by
    intro i _ k _ h
    apply Finset.disjoint_left.mpr
    intro e he h'
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    obtain ⟨l,_,eq⟩ := mem_image.mp h'
    simp at eq
    exact h eq.1.symm
  apply le_trans _ ((net m).weight_mono sub)
  unfold weight
  rw [sum_biUnion disj, mul_assoc]
  have he (i : Fin (m+1)) :
      ((d:ℝ)-2)*(2*((m:ℝ)+1)) ≤ ∑ e ∈ strip H i, (net m).w e := by
    have hh : (d:ℝ) ≤ (row H i).card + (2:ℝ) := by exact_mod_cast row_count L hd i
    rw [strip,sum_image (by intro x _ y _ h;simpa using h)]
    simp only [wt, Bool.false_eq_true, ↓reduceIte, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simpa using sum_le_sum (s := univ) (fun i _ => he i)

/-- v2 L900–908. Exact MST weight, and lightness ≥ n d / 8 for every
d-light seed and every later graph containing it. No favorable tie choices are needed. -/
theorem poor (m d : ℕ) (hl : 4 ≤ d) (hd : d ≤ m+1) :
    let N := net m
    let n := (Fintype.card (V m) : ℝ)
    N.Valid (span m) ∧ N.Connected (span m) ∧
    N.weight (span m) = 2*n-2 ∧
    (∀ T, N.Connected T → N.weight (span m) ≤ N.weight T) ∧
    (∃ H, N.Valid H ∧ N.Light d H) ∧
    ∀ H K, N.Light d H → H ⊆ K → n*d*N.weight (span m) ≤ 8*N.weight K := by
  intro N n
  obtain ⟨hv,hc,hw⟩ := span_ok m
  have eq := le_antisymm hw (span_min hc)
  have hn : n = 2*((m:ℝ)+1) := by simp [n,V]
  obtain ⟨H,hH,_,hL⟩ := N.initLight d
  refine ⟨hv,hc,by rw [hn,show N = net m from rfl,eq];ring,
    fun _ ht => hw.trans (span_min ht),⟨H,hH,hL⟩,?_⟩
  intro J K hJ sub
  change n*d*(net m).weight (span m) ≤ 8*(net m).weight K
  rw [hn,eq]
  have he := (many_heavy hJ hd).trans ((net m).weight_mono sub)
  have h4 : (4:ℝ) ≤ d := by exact_mod_cast hl
  linarith [mul_nonneg (sub_nonneg.mpr h4) (sq_nonneg ((m:ℝ)+1)),
    show 0 ≤ ((m:ℝ)+1)*d by positivity]

end LocalError.BadLight
