import EpicFail.Clean
import EpicFail.Blocking

/-! Stretch three via oriented unblocked two-paths. -/
noncomputable section
namespace EpicFail.Two
open Three
variable {V : Type*} [DecidableEq V] [Fintype V] {E H J : Edges V}
  {B : Blocks V} {r : Sym2 V → ℕ} {f m d : ℕ} {e g : Sym2 V} {x y u v : V}

def pairs (J : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (e : Sym2 V) : Finset (V × V) :=
  (choices J r B (ends e).2 e).image (fun y => ((ends e).1,y))

theorem pair_size : (pairs J r B e).card = (choices J r B (ends e).2 e).card :=
  Finset.card_image_of_injective _ (by intro a b h; exact congrArg Prod.snd h)

theorem pair_spec (hp : (x,y) ∈ pairs J r B e) :
    s(x,(ends e).2) = e ∧ s((ends e).2,y) ∈ J ∧
      r s((ends e).2,y) < r e ∧ Safe B e y := by
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨spec e, choices_spec hz⟩

omit [Fintype V] in
theorem hit (simple : ∀ x, s(x,x) ∉ H)
    (hd : Double H r 2 B) (he : s(x,u) ∈ H) (hg : s(x,v) ∈ H)
    (ha : s(u,y) ∈ H) (hb : s(v,y) ∈ H)
    (hra : r s(u,y) < r s(x,u)) (hrb : r s(v,y) < r s(x,v))
    (hr : r s(x,v) < r s(x,u)) (hs : Safe B s(x,u) y) :
    v ∈ banned B s(x,u) := by
  have xy : x ≠ y := by rintro rfl; exact hra.ne (congrArg r Sym2.eq_swap)
  have uv : u ≠ v := fun eq => hr.ne (by rw [eq])
  have xu : x ≠ u := by rintro rfl; exact simple _ he
  have xv : x ≠ v := by rintro rfl; exact simple _ hg
  have uy : u ≠ y := by rintro rfl; exact simple _ ha
  have vy : v ≠ y := by rintro rfl; exact simple _ hb
  have hc := square_cycle (a := x) (b := u) (c := y) (d := v) (by simp; grind)
  rw [Sym2.eq_swap (a := y) (b := v), Sym2.eq_swap (a := v) (b := x)] at hc
  let C : Edges V := {s(x,u),s(u,y),s(v,y),s(x,v)}
  have sub : C ⊆ H := by simp [C,Finset.insert_subset_iff,he,hg,ha,hb]
  have hl : Last C r s(x,u) := by
    refine ⟨Finset.mem_insert_self _ _,?_⟩
    intro a h
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · contradiction
    · exact hra
    · exact hrb.trans hr
    · exact hr
  obtain ⟨a,hm,hab⟩ := (hd.2 C sub hc _ hl).1 card4
  have hne : a ≠ s(x,u) := by
    have lt : r a < r s(x,u) := (Finset.mem_filter.mp (hd.1 _ hab).2).2
    exact fun eq => lt.ne (congrArg r eq)
  have hy := hs _ (mem_row.mpr hab)
  refine Finset.mem_biUnion.mpr ⟨a,mem_row.mpr hab,Sym2.mem_toFinset.mpr ?_⟩
  simp only [C,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · contradiction
  · simp at hy
  · simp
  · simp

theorem fiber (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (hd : Double H r 2 B) (sub : J ⊆ H) (sparse : ∀ e ∈ J, (row B e).card ≤ m)
    (x y : V) : (J.filter fun e => (x,y) ∈ pairs J r B e).card ≤ 2*m+1 := by
  let S := J.filter fun e => (x,y) ∈ pairs J r B e
  by_cases hn : S.Nonempty
  · obtain ⟨e,he,hm⟩ := Finset.exists_max_image S r hn
    obtain ⟨heJ,heP⟩ := Finset.mem_filter.mp he
    obtain ⟨eq,ha,hra,hs⟩ := pair_spec heP
    have incl : S.erase e ⊆ (banned B e).image (fun v => s(x,v)) := by
      intro g hg
      obtain ⟨hne,hg⟩ := Finset.mem_erase.mp hg
      obtain ⟨hgJ,hgP⟩ := Finset.mem_filter.mp hg
      obtain ⟨eg,hb,hrb,_⟩ := pair_spec hgP
      have hr := lt_of_le_of_ne (hm g hg) (fun h => hne (hi (sub hgJ) (sub heJ) h))
      refine Finset.mem_image.mpr ⟨(ends g).2,?_,eg⟩
      have aux := hit (x := x) (u := (ends e).2) (v := (ends g).2) simple hd
        (by rw [eq]; exact sub heJ) (by rw [eg]; exact sub hgJ) (sub ha) (sub hb)
        (by rw [eq]; exact hra) (by rw [eg]; exact hrb)
        (by rw [eq,eg]; exact hr) (by rw [eq]; exact hs)
      rwa [eq] at aux
    have lb := (Finset.card_le_card incl).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem he] at lb
    have cap : (banned B e).card ≤ m*2 := by
      refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right _ (sparse _ heJ))
      intro a _
      obtain ⟨⟨u,v⟩,rfl⟩ := endpoints a
      rw [Sym2.toFinset_mk_eq]
      exact Finset.card_le_two
    change S.card ≤ _
    omega
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp


theorem upper_count (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (hd : Double H r 2 B) (sub : J ⊆ H) (sparse : ∀ e ∈ J, (row B e).card ≤ m) :
    ∑ e ∈ J, (pairs J r B e).card ≤ (Fintype.card V)^2 * (2*m+1) := by
  let P := pairs J r B
  calc
    _ = ∑ e ∈ J, ∑ p : V × V, if p ∈ P e then (1:ℕ) else 0 := by simp [P]
    _ = ∑ p : V × V, (J.filter fun e => p ∈ P e).card := by
      rw [Finset.sum_comm]
      simp
    _ ≤ _ := by
      refine (Finset.univ.sum_le_card_nsmul _ (2*m+1)
        (fun p _ => fiber simple hi hd sub sparse p.1 p.2)).trans ?_
      simp [Fintype.card_prod,smul_eq_mul,sq]

theorem lower_count (hi : Set.InjOn r (J : Set (Sym2 V)))
    (sparse : ∀ e ∈ J, (row B e).card ≤ m) (hd : 2*m ≤ d)
    (hn : Fintype.card V * (6*d) ≤ J.card) :
    J.card * d ≤ ∑ e ∈ J, (pairs J r B e).card := by
  let bad := Finset.univ.biUnion (few J r (3*d))
  have hb : bad.card ≤ Fintype.card V * (3*d) := by
    simpa only [Finset.card_univ] using
      Finset.card_biUnion_le_card_mul Finset.univ (few J r (3*d)) (3*d) (fun x _ => few_bound hi x _)
  have good : J.card ≤ 2 * (J \ bad).card := by
    have hh : J.card ≤ (J \ bad).card + bad.card := Finset.card_le_card_sdiff_add_card
    have eq : Fintype.card V * (6*d) = 2 * (Fintype.card V * (3*d)) := by ring
    omega
  refine (Nat.mul_le_mul_right d good).trans ?_
  rw [show 2*(J \ bad).card*d = (J \ bad).card*(2*d) by ring]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.sdiff_subset (s := J) (t := bad)))
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  rw [pair_size]
  apply choices_size sparse he hd
  have hm : (ends e).2 ∈ e := by
    have h : (ends e).2 ∈ s((ends e).1,(ends e).2) := by simp
    rwa [spec] at h
  exact le_of_not_gt fun lt => hn (Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_univ _,Finset.mem_filter.mpr ⟨he,hm,lt⟩⟩)

omit [DecidableEq V] in
theorem simple_size (J : Edges V) : J.card ≤ (Fintype.card V)^2 := by
  have h : J.card ≤ (Finset.univ : Finset (V × V)).card :=
    Finset.card_le_card_of_injOn ends (fun _ _ => Finset.mem_univ _) (by
      intro e _ g _ he
      exact (spec e).symm.trans ((congrArg (fun p : V × V => s(p.1,p.2)) he).trans (spec g)))
  simpa [sq] using h

theorem sparse_bound (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set (Sym2 V)))
    (hd : Double H r 2 B) (sub : J ⊆ H) (sparse : ∀ e ∈ J, (row B e).card ≤ 2*f)
    (hf : 0 < f) : J.card^2 ≤ 60 * (Fintype.card V)^3 * f := by
  let n := Fintype.card V
  by_cases hn : J.card ≤ 24 * n * f
  · calc
      J.card^2 = J.card*J.card := by ring
      _ ≤ 24*n*f*n^2 := Nat.mul_le_mul hn (simple_size J)
      _ = 24*(Fintype.card V)^3*f := by unfold n; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hj : 0 < J.card := by omega
  obtain ⟨e,_⟩ := Finset.card_pos.mp hj
  have pos : 0 < n := Fintype.card_pos_iff.mpr ⟨(ends e).1⟩
  let d := J.card / (6*n)
  have hpos : 0 < 6*n := by omega
  have hsmall : n * (6*d) ≤ J.card := by
    rw [show n*(6*d) = (6*n)*d by ring]
    exact Nat.mul_div_le _ _
  have hd' : 2*(2*f) ≤ d := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    rw [show 2*(2*f)*(6*n) = 24*n*f by ring]
    omega
  have large : J.card ≤ 12*n*d := by
    have lt : J.card < 6*n*(d+1) := Nat.lt_mul_div_succ _ hpos
    exact lt.le.trans ((Nat.mul_le_mul_left (6*n) (show d+1 ≤ 2*d by omega)).trans
      (by apply le_of_eq; ring))
  have le := (lower_count (fun _ ha _ hb => hi (sub ha) (sub hb)) sparse hd' hsmall).trans
    (upper_count simple hi hd sub sparse)
  calc
    J.card^2 = J.card*J.card := by ring
    _ ≤ J.card*(12*n*d) := Nat.mul_le_mul_left _ large
    _ = 12*n*(J.card*d) := by ring
    _ ≤ 12*n*(n^2*(2*(2*f)+1)) := Nat.mul_le_mul_left _ le
    _ ≤ 12*n*(n^2*(5*f)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by unfold n; ring

/-- Theorem 1.6, upper half. A direct proof through the corrected greedy construction. -/
theorem theorem_one_six_upper (E : Edges V) (w : Weight V) (hs : ∀ x, s(x,x) ∉ E)
    (hf : 0 < f) :
    ∃ H ⊆ E, EFT E H w f 3 ∧ H.card^2 ≤ 240 * (Fintype.card V)^3 * f := by
  obtain ⟨H,sub,eft,r,B,ho,hd,hb⟩ := greedy_certificate E w f 2 (by decide)
  obtain ⟨J,hJ,hsize,hrow⟩ := prune_rows hb
  have le := sparse_bound (fun x h => hs x (sub h)) ho.1 hd hJ hrow hf
  refine ⟨H,sub,eft,(Nat.pow_le_pow_left hsize 2).trans ?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ le).trans (by apply le_of_eq; ring)

end EpicFail.Two
