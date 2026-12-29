import UniqueShortestPaths.Mixed
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic

/-! A cyclic rematching of ordinary side occurrences. Part I.
The dual vertices are the matched face pairs. A step goes from the
owner of a colorful side to the owner of its ordinary gray match.
Each dual vertex has at least two outgoing and two incoming steps.
We shall need two different, nonzero first-hit displacements, in each
direction, for each ordered pair of vertices including equal ends. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport Finset
open scoped Classical
variable {I D : Type*} {a b : D → I}

def Branch (a : D → I) := ∀ i, ∃ d e, a d = i ∧ a e = i ∧ d ≠ e

abbrev Charge (D : Type*) := (D → ℕ) →+ ℤ

def take (d : D) : Charge D where
  toFun w := w d
  map_zero' := by simp
  map_add' := by simp

inductive First (a b : D → I) (i : I) : I → Charge D → Prop
  | stop : First a b i i 0
  | step (d : D) {L} (h : a d ≠ i) (r : First a b i (b d) L) :
      First a b i (a d) (take d + L)

def Trip (a b : D → I) (i j : I) (L : Charge D) :=
  ∃ d R, a d = j ∧ First a b i (b d) R ∧ L = take d + R

variable {i j : I} {L : Charge D}

theorem first (h : Irreducible a b) (i j : I) : ∃ L, First a b i j L := by
  refine h {k | ∃ L, First a b i k L} ⟨i,0,.stop⟩ ?_ j
  rintro d ⟨R,r⟩
  by_cases he : a d = i
  · rw [he]; exact ⟨_,.stop⟩
  exact ⟨_,.step d he r⟩

theorem First.nonneg (r : First a b i j L) (w : D → ℕ) : 0 ≤ L w := by
  induction r with
  | stop => simp
  | step d _ _ ih => exact add_nonneg (Int.natCast_nonneg _) ih

theorem Trip.pos (r : Trip a b i j L) {w : D → ℕ} (h : ∀ d, 0 < w d) : 0 < L w := by
  obtain ⟨d,R,_,rr,rfl⟩ := r
  exact add_pos_of_pos_of_nonneg (Int.natCast_pos.mpr (h d)) (rr.nonneg w)

/-- Restart from a specified occurrence, if present. -/
theorem suffix (r : First a b i j L) {e : D} (he : L (unit e) ≠ 0) :
    ∃ R, Trip a b i (a e) R ∧ R (fun _ => 1) ≤ L (fun _ => 1) := by
  induction r with
  | stop => exact (he rfl).elim
  | @step d M _ rr ih =>
    by_cases h : d = e
    · subst d
      exact ⟨_,⟨e,M,rfl,rr,rfl⟩,le_rfl⟩
    have hm : M (unit e) ≠ 0 := by simpa [take,unit,h] using he
    obtain ⟨R,hr,hR⟩ := ih hm
    exact ⟨_,hr,hR.trans (le_add_of_nonneg_left (Int.natCast_nonneg _))⟩

theorem two (h : Irreducible a b) (ha : Branch a) (i j : I) :
    ∃ L R, Trip a b i j L ∧ Trip a b i j R ∧ L ≠ R := by
  obtain ⟨d,e,hd,he,hne⟩ := ha j
  obtain ⟨M,hm⟩ := first h i (b d)
  refine ⟨take d + M,?_⟩
  have hl : Trip a b i j (take d + M) := ⟨d,M,hd,hm,rfl⟩
  by_cases hz : M (unit e) = 0
  · obtain ⟨N,hn⟩ := first h i (b e)
    refine ⟨_,hl,⟨e,N,he,hn,rfl⟩,?_⟩
    intro eq
    have hh := DFunLike.congr_fun eq (unit e)
    have nn := hn.nonneg (unit e)
    simp only [AddMonoidHom.add_apply,hz,add_zero] at hh
    have z : take d (unit e) = 0 := by simp [take,unit,hne]
    have u : take e (unit e) = 1 := by simp [take,unit]
    omega
  obtain ⟨R,hr,hle⟩ := suffix hm hz
  rw [he] at hr
  refine ⟨R,hl,hr,?_⟩
  intro eq
  rw [← eq,AddMonoidHom.add_apply] at hle
  have : take d (fun _ => 1) = 1 := rfl
  omega

theorem rev (h : Irreducible a b) : Irreducible b a := by
  intro A hA hc j
  by_contra hn
  obtain ⟨k,hk⟩ := hA
  exact h Aᶜ ⟨j,hn⟩ (fun d he ht => he (hc d ht)) k hk

variable [Fintype D] [Fintype I]

/- Avoid finitely many equalities with integer coefficients.
The temporary one-vertex network imposes no restrictions. -/
omit [Fintype I] in
theorem generic (s : Finset (Charge D)) (hn : ∀ L ∈ s, L ≠ 0) :
    ∃ w : D → ℕ, (∀ d, 0 < w d) ∧ ∀ L ∈ s, L w ≠ 0 := by
  let a : D → Unit := fun _ => ()
  have h : Irreducible a a := by
    rintro A ⟨⟨⟩,he⟩ _ ⟨⟩
    exact he
  have sep (L : ↥s) : ∃ w, Balanced a a w ∧ L.val w ≠ 0 := by
    by_contra! ht
    exact hn _ L.property (AddMonoidHom.ext fun w => ht w (fun _ => rfl))
  obtain ⟨w,_,hp,hw⟩ := avoid h (fun L : ↥s => L.val) sep univ
  exact ⟨w,hp,fun L hL => hw ⟨L,hL⟩ (mem_univ _)⟩

def DistinctTrips (a b : D → I) (w : D → ℕ) (p : ℕ) :=
  ∀ i j, ∃ L R, Trip a b i j L ∧ Trip a b i j R ∧
    (L w : ZMod p) ≠ 0 ∧ (R w : ZMod p) ≠ 0 ∧ (L w : ZMod p) ≠ (R w : ZMod p)

theorem choose (h : Irreducible a b) (ha : Branch a) (hb : Branch b) :
    ∃ (p : ℕ) (w : D → ℕ), p.Prime ∧ (∀ d, (w d : ZMod p) ≠ 0) ∧
    Function.Injective (fun d => (w d : ZMod p)) ∧
    DistinctTrips a b w p ∧ DistinctTrips b a w p := by
  choose L R ht hu hd using two h ha
  choose F G hf hg he using two (rev h) hb
  let E := {x : D × D // x.1 ≠ x.2}
  let s := (univ.image (fun x : I × I => L x.1 x.2 - R x.1 x.2)) ∪
    (univ.image (fun x : I × I => F x.1 x.2 - G x.1 x.2)) ∪
    (univ.image (fun x : E => take x.val.1 - take x.val.2))
  have hn : ∀ C ∈ s, C ≠ 0 := by
    intro C hc
    simp only [s,mem_union,mem_image,mem_univ,true_and] at hc
    rcases hc with ((⟨x,rfl⟩|⟨x,rfl⟩)|⟨x,rfl⟩)
    · exact sub_ne_zero.mpr (hd _ _)
    · exact sub_ne_zero.mpr (he _ _)
    apply sub_ne_zero.mpr
    intro eq
    have eq' := DFunLike.congr_fun eq (unit x.val.2)
    simp [take,unit,x.property] at eq'
  obtain ⟨w,hp,hw⟩ := generic s hn
  let t := (univ.image (fun x : I × I => L x.1 x.2 w)) ∪
    (univ.image (fun x : I × I => R x.1 x.2 w)) ∪
    (univ.image (fun x : I × I => F x.1 x.2 w)) ∪
    (univ.image (fun x : I × I => G x.1 x.2 w)) ∪ (univ.image (fun d => (w d : ℤ)))
  obtain ⟨p,hp',hp''⟩ := Nat.exists_infinite_primes ((∑ z ∈ t, z.natAbs) + 1)
  have val (z : ℤ) (hz : z ∈ t) (hpos : 0 < z) : ((z : ZMod p).val : ℤ) = z := by
    have hb := single_le_sum (f := fun z : ℤ => z.natAbs) (fun _ _ => Nat.zero_le _) hz
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
    simp only [Int.natAbs_natCast] at hb
    rw [Int.cast_natCast,ZMod.val_natCast_of_lt (by omega)]
  have valw (d : D) : (w d : ZMod p).val = w d := by
    have hj := val (w d) (mem_union_right _ (mem_image_of_mem _ (mem_univ d)))
      (Int.natCast_pos.mpr (hp d))
    rw [Int.cast_natCast] at hj
    exact Int.ofNat_injective hj
  refine ⟨p,w,hp'',fun d e => ?_,?_,?_,?_⟩
  · have := valw d
    rw [e,ZMod.val_zero] at this
    exact (hp d).ne this
  · intro d e hde
    by_contra hne
    have hx := hw _ (mem_union_right _ (mem_image_of_mem _ (mem_univ (⟨(d,e),hne⟩ : E))))
    have eq := (valw d).symm.trans ((congrArg ZMod.val hde).trans (valw e))
    exact hx (by simp [take,eq])
  · intro i j
    have hl := (ht i j).pos hp
    have hr := (hu i j).pos hp
    have vl := val _ (show L i j w ∈ t by
      simp only [t,mem_union]; left; left; left; left; exact mem_image_of_mem _ (mem_univ (i,j))) hl
    have vr := val _ (show R i j w ∈ t by
      simp only [t,mem_union]; left; left; left; right; exact mem_image_of_mem _ (mem_univ (i,j))) hr
    have ne := hw _ (show L i j - R i j ∈ s by
      simp only [s,mem_union]; left; left; exact mem_image_of_mem _ (mem_univ (i,j)))
    refine ⟨_,_,ht i j,hu i j,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [h,ZMod.val_zero] at vl; omega
    · rw [h,ZMod.val_zero] at vr; omega
    rw [h] at vl
    rw [AddMonoidHom.sub_apply] at ne
    omega
  intro i j
  have hl := (hf i j).pos hp
  have hr := (hg i j).pos hp
  have vl := val _ (show F i j w ∈ t by
    simp only [t,mem_union]; left; left; right; exact mem_image_of_mem _ (mem_univ (i,j))) hl
  have vr := val _ (show G i j w ∈ t by
    simp only [t,mem_union]; left; right; exact mem_image_of_mem _ (mem_univ (i,j))) hr
  have ne := hw _ (show F i j - G i j ∈ s by
    simp only [s,mem_union]; left; right; exact mem_image_of_mem _ (mem_univ (i,j)))
  refine ⟨_,_,hf i j,hg i j,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [h,ZMod.val_zero] at vl; omega
  · rw [h,ZMod.val_zero] at vr; omega
  rw [h] at vl
  rw [AddMonoidHom.sub_apply] at ne
  omega

end UniqueShortestPaths.Twist
