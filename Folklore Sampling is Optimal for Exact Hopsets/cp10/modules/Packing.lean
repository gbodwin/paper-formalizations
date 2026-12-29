import ShiftGraph
import ChordGraph
namespace BH.Source
open Finset
open Classical

noncomputable def ends (F : Step) (m : ℕ) (a : Label) :=
  (track F a 0,track F a m)

def Packed (F : Step) (m : ℕ) (I : Finset Label) : Prop :=
  Set.InjOn (ends F m) I ∧ (I.image (ends F m)).card = I.card ∧
  (∀ i x, (I.filter (fun a => (i,x) ∈ verts F (m+1) a)).card ≤ (I.image Prod.fst).card) ∧
  ∀ i z : ℕ, 0 < z → i+z ≤ m → ∀ x y : Point,
    (I.filter fun a => (i,x) ∈ verts F (m+1) a ∧
      (i+z,y) ∈ verts F (m+1) a).card*z ≤ m+1

theorem pack {F : Step} {m n q : ℕ} {I : Finset Label}
    (hm : 1 ≤ m) (scale : 16*q*Real.log n ≤ (m:ℝ)+1)
    (ord : Ordered F) (reg : Regular F (m+1) n q I) (ld : Loads F (m+1) n q I) :
    Packed F m I := by
  have sep (a : Label) (ha : a ∈ I) (b : Label) (hb : b ∈ I) (lt : a.1 < b.1)
      (eq : ends F m a = ends F m b) : False := by
    have e : track F a 0 = track F b 0 := congrArg Prod.fst eq
    have e' : track F a m = track F b m := congrArg Prod.snd eq
    have c := segment ord (m+1) a b 0 m (track F a 0) (track F a m)
      (by simp [on_track]) (by simp [on_track])
      (by simp [on_track,e]) (by simp [on_track,e'])
    rcases reg _ ha _ hb lt with h|h
    · omega
    have gap : (1:ℝ) ≤ (b.1:ℝ)-a.1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + a.1 ≤ b.1 by omega)
    have bnd := (le_div_iff₀ (by linarith : (0:ℝ) < (b.1:ℝ)-a.1)).mp h
    have c' : (m:ℝ)+1 ≤ common (verts F (m+1)) a b := by exact_mod_cast c
    linarith [mul_le_mul_of_nonneg_left gap
      (Nat.cast_nonneg (α:=ℝ) (common (verts F (m+1)) a b))]
  have inj : Set.InjOn (ends F m) I := by
    intro a ha b hb he
    rcases lt_trichotomy a.1 b.1 with h|h|h
    · exact (sep _ ha _ hb h he).elim
    · have e : track F a 0 = track F b 0 := congrArg Prod.fst he
      exact Prod.ext h (by simpa [track] using e)
    exact (sep _ hb _ ha h he.symm).elim
  refine ⟨inj,card_image_iff.mpr inj,?_,?_⟩
  · intro i x
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      exact mem_image_of_mem _ (mem_filter.mp ha).1
    intro a ha b hb h
    by_contra ne
    exact disjoint_left.mp (parallel F _ _ _ h ne) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  intro i z hz hi x y
  have pos : (0:ℝ) < z := by exact_mod_cast hz
  have bound := ld i z hz x y
  have le : max (16*q*Real.log n/z) 1 ≤ ((m:ℝ)+1)/z := by
    apply max_le (div_le_div_of_nonneg_right scale pos.le)
    apply (le_div_iff₀ pos).mpr
    rw [one_mul]
    exact_mod_cast (show z ≤ m+1 by omega)
  exact_mod_cast (le_div_iff₀ pos).mp (bound.trans le)

noncomputable def ranks4 (q C : ℕ) := Icc q (C*q)
noncomputable def seeds4 (M : ℕ) :=
  (Icc 1 (M/2)).image fun (s : ℕ) => ((0:ℝ),(s:ℝ))
noncomputable def family4 (M C q : ℕ) := ranks4 q C ×ˢ seeds4 M

theorem count4 (M C q : ℕ) :
    (family4 M C q).card = (C*q+1-q)*(M/2) := by
  rw [family4,card_product,ranks4,Nat.card_Icc,seeds4,card_image_iff.mpr]
  · rw [Nat.card_Icc, Nat.add_sub_cancel]
  intro i _ j _ he
  exact Nat.cast_injective (R:=ℝ) (congrArg Prod.snd he)

theorem start4 (M C q : ℕ) (hq : 1 ≤ q) (a : Label) (ha : a ∈ family4 M C q) :
    Start4 M C q a := by
  rcases a with ⟨j,s⟩
  obtain ⟨hr,hs⟩ := mem_product.mp ha
  obtain ⟨l,u⟩ := mem_Icc.mp hr
  obtain ⟨t,ht,e⟩ := mem_image.mp hs
  change ((0:ℝ),(t:ℝ)) = s at e
  subst s
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨⟨rfl,⟨t,by simp⟩,?_,?_⟩,?_,?_,?_⟩
  · dsimp only; exact_mod_cast hl
  · dsimp only; exact_mod_cast (show t ≤ M by omega)
  · dsimp only; exact_mod_cast (show 2*t ≤ M by omega)
  · apply (le_div_iff₀ hq').mpr
    rw [one_mul]
    exact_mod_cast l
  apply (div_le_iff₀ hq').mpr
  exact_mod_cast u

noncomputable def middle (R : ℕ) := Icc ((R+2)/3) (2*R/3)
noncomputable def seeds5 (R : ℕ) :=
  (middle R ×ˢ middle R).image fun s => ((s.1:ℝ),(s.2:ℝ))
noncomputable def family5 (R k : ℕ) := range (k+2) ×ˢ seeds5 R

theorem count5 (R k : ℕ) :
    (family5 R k).card = (k+2)*(2*R/3+1-(R+2)/3)^2 := by
  rw [family5,card_product,card_range,seeds5,card_image_iff.mpr]
  · rw [card_product,middle,Nat.card_Icc,sq]
  intro i _ j _ he
  exact Prod.ext (Nat.cast_injective (R:=ℝ) (congrArg Prod.fst he))
    (Nat.cast_injective (R:=ℝ) (congrArg Prod.snd he))

theorem start5 (R k : ℕ) (a : Label) (ha : a ∈ family5 R k) :
    a.1 < k+2 ∧ Central R a.2 := by
  obtain ⟨hr,hs⟩ := mem_product.mp ha
  refine ⟨mem_range.mp hr,?_⟩
  obtain ⟨⟨i,j⟩,h,e⟩ := mem_image.mp hs
  rw [← e]
  simp only [mem_product,middle,mem_Icc] at h
  refine ⟨⟨⟨i,by simp⟩,⟨j,by simp⟩⟩,?_,?_,?_,?_⟩
  all_goals dsimp only
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    exact_mod_cast (show R ≤ i*3 by omega)
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<3)]
    exact_mod_cast (show i*3 ≤ 2*R by omega)
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    exact_mod_cast (show R ≤ j*3 by omega)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<3)]
  exact_mod_cast (show j*3 ≤ 2*R by omega)

theorem assemble4 (M C m q n : ℕ) (hq : 1 ≤ q) (hn : 3 ≤ n) (hm : 1 ≤ m)
    (fit : 4*(m+1)*C ≤ M) (size : (C*q+1-q)*(M/2) ≤ n^2)
    (scale : 16*q*Real.log n ≤ (m:ℝ)+1) :
    ∃ w : Space m ℝ,
      (∀ a ∈ family4 M C q, Geodesic4 M C m (offsets w) (track (shifted m q w) a)) ∧
      Loads (shifted m q w) (m+1) n q (family4 M C q) ∧
      Packed (shifted m q w) m (family4 M C q) := by
  obtain ⟨w,h,reg,ld⟩ := graph4 M C m q n hq hn fit (family4 M C q)
    (by rw [count4]; exact size) (start4 M C q hq)
  exact ⟨w,h,ld,pack hm scale (ordered_shifts m q w) reg ld⟩

theorem assemble5 (m k n R : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m)
    (x y : ℕ → ℝ) (r : ℝ) (h : ConvexData k r x y) (hR : 0 < R)
    (safe : (m:ℝ)*(16*r^3/(k+2:ℝ)) ≤ R/8)
    (size : (k+2)*(2*R/3+1-(R+2)/3)^2 ≤ n^2)
    (scale : 16*(↑(k+2:ℕ):ℝ)*Real.log n ≤ (m:ℝ)+1) :
    ∃ w : ChSpace m k,
      (∀ a ∈ family5 R k, Unique5 R x y (fun i => indexAt m k i w) m
          (track (chordSteps m k x y w) a) ∧
        stopped R (chordSteps m k x y w) (m+1) a = verts (chordSteps m k x y w) (m+1) a) ∧
      Loads (chordSteps m k x y w) (m+1) n (k+2) (family5 R k) ∧
      Packed (chordSteps m k x y w) m (family5 R k) := by
  obtain ⟨w,U,reg,ld⟩ := graph5 m k n hn x y r R h (by exact_mod_cast hR) safe
    (family5 R k) (by rw [count5]; exact size) (start5 R k)
  exact ⟨w,U,ld,pack hm scale (ordered_chords x y (fun i hi => (adjacent h i hi).2) w) reg ld⟩
end BH.Source
