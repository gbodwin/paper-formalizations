import OnlineReachabilityPreservers.ProjectionBandRange

/-! Extracting a weakly uniform incidence block with high means on both sides. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {E A B : Type*} [DecidableEq A] [DecidableEq B]
variable {S T U : Finset E} {f : E → A} {g : E → B}

private theorem upper_fiber_sum (sub : T ⊆ S) (a C : ℕ)
    (cap : ∀ x ∈ T, a * projectionFiberCard S f (f x) ≤ C) :
    a*T.card ≤ C*(T.image f).card := by
  calc
    a*T.card = ∑ y ∈ T.image f, a * projectionFiberCard T f y := by
      rw [← mul_sum]
      exact congrArg (a * ·) (card_eq_sum_card_image f T)
    _ ≤ ∑ _y ∈ T.image f, C := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans (cap x hx)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

private theorem lower_fiber_sum (a C : ℕ)
    (large : ∀ x ∈ T, C ≤ a * projectionFiberCard S f (f x)) :
    C*(T.image f).card ≤ a*S.card := by
  calc
    _ = ∑ _y ∈ T.image f, C := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ T.image f, a * projectionFiberCard S f y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact large _ hx
    _ ≤ _ := by
      rw [← mul_sum]
      unfold projectionFiberCard
      rw [sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)

/- Choose a single dyadic class of the second coordinate. -/
variable {D : ℕ}

private theorem second_class (g : E → B) (active : S.Nonempty)
    (cap : BandLimit U g D) (inside : S ⊆ U) (many : U.card ≤ 4*S.card) :
    ∃ T ⊆ S, S.card ≤ 2*(Nat.log 2 D+1)*T.card ∧
      S.card*(T.image g).card ≤ 2*T.card*(S.image g).card ∧
      ProjectionWeakUniform T g 2 := by
  classical
  let N := (S.image g).card
  let L := Nat.log 2 D+1
  let d (x : E) := projectionFiberCard S g (g x)
  let R := S.filter fun x => 2*N*d x < S.card
  let H := S \ R
  have rs : R ⊆ S := filter_subset _ _
  have hs : H ⊆ S := sdiff_subset
  have split : H.card+R.card=S.card := card_sdiff_add_card_eq_card rs
  have pos : 0 < N := card_pos.mpr (active.image g)
  have small : 2*R.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = 2*N*R.card := by ring
      _ ≤ S.card*(R.image g).card := upper_fiber_sum rs _ _ (fun _ h => (mem_filter.mp h).2.le)
      _ ≤ S.card*N := Nat.mul_le_mul_left _ (card_le_card (image_mono g rs))
  let band (x : E) := Nat.log 2 (d x)
  let group (j : ℕ) := H.filter fun x => band x=j
  have high (x) (hx : x ∈ H) : S.card ≤ 2*N*d x :=
    le_of_not_gt fun lt => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hs hx,lt⟩)
  obtain ⟨a,index⟩ := cap.window inside many high (card_pos.mp
    (by have := card_pos.mpr active; omega)) active
  let window := Icc a (a+Nat.log 2 D)
  obtain ⟨j,_,best⟩ := exists_max_image window (fun j => (group j).card)
    (nonempty_Icc.mpr (Nat.le_add_right ..))
  let T := group j
  have sub : T ⊆ S := (filter_subset _ _).trans hs
  have mass : S.card ≤ 2*L*T.card := by
    have le : H.card ≤ L*T.card := calc
      H.card = ∑ i ∈ window, (group i).card := card_eq_sum_card_fiberwise
        (s := H) (t := window) (f := band) index
      _ ≤ ∑ _i ∈ window, T.card := sum_le_sum best
      _ = _ := by simp [window,Nat.card_Icc,L]; left; omega
    rw [mul_assoc]
    omega
  have same {x y : E} (hx : x ∈ T) (eq : g x = g y) (hy : y ∈ S) : y ∈ T := by
    have h := mem_filter.mp hx
    have de : d x = d y := by simp only [d,eq]
    have hh : y ∈ H := by
      refine mem_sdiff.mpr ⟨hy,fun bad => (mem_sdiff.mp h.1).2 ?_⟩
      exact mem_filter.mpr ⟨sub hx,de.symm ▸ (mem_filter.mp bad).2⟩
    exact mem_filter.mpr ⟨hh,by unfold band; rw [← de]; exact h.2⟩
  have exactSize : S.filter (fun y => g y ∈ T.image g) = T := by
    ext y
    constructor
    · intro h
      obtain ⟨hy,on⟩ := mem_filter.mp h
      obtain ⟨x,hx,e⟩ := mem_image.mp on
      exact same hx e hy
    exact fun h => mem_filter.mpr ⟨sub h,mem_image_of_mem g h⟩
  have total : ∑ y ∈ T.image g, projectionFiberCard S g y = T.card := by
    unfold projectionFiberCard
    rw [sum_card_fiberwise_eq_card_filter,exactSize]
  refine ⟨T,sub,mass,?_,?_⟩
  · rw [mul_right_comm,← total,mul_comm S.card]
    rw [← smul_eq_mul,← sum_const,mul_sum]
    apply sum_le_sum
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact le_of_not_gt fun lt => (mem_sdiff.mp (mem_filter.mp hx).1).2
      (mem_filter.mpr ⟨sub hx,by simpa [d,N,mul_assoc] using lt⟩)
  · intro y
    by_cases hit : y ∈ T.image g
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
      rw [← total,← smul_eq_mul,← sum_const,mul_sum]
      apply sum_le_sum
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have pw : 0 < d w := card_pos.mpr ⟨w,mem_filter.mpr ⟨sub hw,rfl⟩⟩
      have eq : Nat.log 2 (d x) = Nat.log 2 (d w) :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hw).2.symm
      have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d x)
      rw [eq,pow_succ'] at high
      exact (card_le_card (filter_subset_filter _ sub)).trans
        (high.le.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pw.ne')))
    · have empty : T.filter (fun x => g x=y) = ∅ := eq_empty_of_forall_notMem fun x h =>
        hit (mem_image.mpr ⟨x,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      simp [projectionFiberCard,empty]


private theorem cubic_density {M m u a b p n B : ℕ}
    (pm : 0 < m) (pu : 0 < u) (le : u ≤ m) (pp : 0 < p) (pb : 0 < B)
    (first : u*p ≤ 8*M*a) (second : u*B ≤ 2*m*b) (band : M*B ≤ 8*m*n)
    (score : m^3*(a*b) ≤ u^3*(p*B)) :
    m*a ≤ 64*u*p ∧ m*b ≤ 64*u*n := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2*u*B by positivity)
    calc
      _ = m^3*a*(u*B) := by ring
      _ ≤ m^3*a*(2*m*b) := Nat.mul_le_mul_left _ second
      _ = (m^3*(a*b))*(2*m) := by ring
      _ ≤ (u^3*(p*B))*(2*m) := Nat.mul_le_mul_right _ score
      _ = (2*u*p)*(m*u*B)*u := by ring
      _ ≤ (64*u*p)*(m*u*B)*m := Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))) le
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2*u*p by positivity)
    calc
      _ = m^3*b*(u*p) := by ring
      _ ≤ m^3*b*(8*M*a) := Nat.mul_le_mul_left _ first
      _ = (m^3*(a*b))*(8*M) := by ring
      _ ≤ (u^3*(p*B))*(8*M) := Nat.mul_le_mul_right _ score
      _ = (8*u^3*p)*(M*B) := by ring
      _ ≤ (8*u^3*p)*(8*m*n) := Nat.mul_le_mul_left _ band
      _ = (64*u*n)*(m*u*p)*u := by ring
      _ ≤ (64*u*n)*(m*u*p)*m := Nat.mul_le_mul_left _ le
      _ = _ := by ring

def LogBlockDensity (S T : Finset E) (f : E → A) : Prop :=
  S.card*(T.image f).card ≤ (1024*(Nat.log 2 S.card+1))*T.card*(S.image f).card

def BandDensity (D : ℕ) (S T : Finset E) (f : E → A) : Prop :=
  S.card*(T.image f).card ≤ (1024*(Nat.log 2 D+1))*T.card*(S.image f).card

private theorem transfer_density {V : Finset E}
    (vu : V ⊆ U) (keep : U.card ≤ 2*V.card)
    (floor : S.card ≤ 8*(Nat.log 2 D+1)*T.card)
    (h : E → A)
      (base : T.card*(U.image h).card ≤ 64*U.card*(S.image h).card) : BandDensity D S V h := by
    unfold BandDensity
    calc
      _ ≤ (8*(Nat.log 2 D+1)*T.card)*(U.image h).card :=
        Nat.mul_le_mul floor (card_le_card (image_mono h vu))
      _ = 8*(Nat.log 2 D+1)*(T.card*(U.image h).card) := by ring
      _ ≤ 8*(Nat.log 2 D+1)*(64*(2*V.card)*(S.image h).card) :=
        Nat.mul_le_mul_left _ (base.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ keep)))
      _ = _ := by ring

private theorem one_bounded_axis (f : E → A) (g : E → B) (active : S.Nonempty)
    (cap : BandLimit S g D) {R : Finset E} (inside : R ⊆ S) (many : S.card ≤ 4*R.card)
    (low : ∀ x ∈ R, (S.image f).card * projectionFiberCard S f (f x) ≤ 8*S.card) :
    ∃ V ⊆ S, V.Nonempty ∧ ProjectionWeakUniform V f 64 ∧ ProjectionWeakUniform V g 64 ∧
      BandDensity D S V f ∧ BandDensity D S V g := by
  have sp := card_pos.mpr active
  have rp : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨T,tr,heavy,band,weak⟩ := second_class g rp cap inside many
  have tp : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr rp).trans_le heavy))
  obtain ⟨U,ut,hit,score,uf,ug⟩ := exists_cubic_projection_optimum tp f g
  have us := ut.trans (tr.trans inside)
  have ts := tr.trans inside
  have fcap := upper_fiber_sum (f := f) us _ _ (fun x hx => low x (tr (ut hx)))
  have gcap := upper_fiber_sum (f := g) ut _ _ (fun x _ => weak (g x))
  have band' : S.card*(T.image g).card ≤ 8*T.card*(S.image g).card := calc
    _ ≤ 4*R.card*(T.image g).card := Nat.mul_le_mul_right _ many
    _ = 4*(R.card*(T.image g).card) := by ring
    _ ≤ 4*(2*T.card*(R.image g).card) := Nat.mul_le_mul_left _ band
    _ = 8*T.card*(R.image g).card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (image_mono g inside))
  rw [mul_comm _ U.card] at fcap gcap
  have both := cubic_density (card_pos.mpr tp) (card_pos.mpr hit) (card_le_card ut)
    (card_pos.mpr (active.image f)) (card_pos.mpr (tp.image g)) fcap gcap band'
    (score.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_card (image_mono f ts)))))
  obtain ⟨V,vu,keep,vf,vg⟩ := two_power_tail_trim (d := 2) (by decide) uf ug
  have floor : S.card ≤ 8*(Nat.log 2 D+1)*T.card := calc
    _ ≤ 4*(2*(Nat.log 2 D+1)*T.card) := many.trans (Nat.mul_le_mul_left _ heavy)
    _ = 8*(Nat.log 2 D+1)*T.card := by ring
  exact ⟨V,vu.trans us,card_pos.mp (by have := card_pos.mpr hit; omega),
    fun y => (vf y).trans (Nat.mul_le_mul_right _ (by decide)),
    fun y => (vg y).trans (Nat.mul_le_mul_right _ (by decide)),transfer_density vu keep floor f both.1,
    transfer_density vu keep floor g both.2⟩

private theorem density_trans (active : T.Nonempty)
    (scale : S.card*(T.image f).card ≤ T.card*(S.image f).card)
    (dens : BandDensity D T U f) : BandDensity D S U f := by
  unfold BandDensity at *
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr active)
  calc
    _ = S.card*(T.card*(U.image f).card) := by ring
    _ ≤ S.card*(1024*(Nat.log 2 D+1)*U.card*(T.image f).card) := Nat.mul_le_mul_left _ dens
    _ = 1024*(Nat.log 2 D+1)*U.card*(S.card*(T.image f).card) := by ring
    _ ≤ 1024*(Nat.log 2 D+1)*U.card*(T.card*(S.image f).card) :=
      Nat.mul_le_mul_left _ scale
    _ = _ := by ring

private theorem high_support (active : S.Nonempty)
    (large : ∀ x ∈ T, 8*S.card < (S.image f).card * projectionFiberCard S f (f x)) :
    8*(T.image f).card ≤ (S.image f).card := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr active)
  rw [mul_right_comm]
  exact lower_fiber_sum _ _ (fun x h => (large x h).le)

/-- A single logarithm suffices in both means. If neither low side
carries a quarter, the remaining incidence set improves both means.
Otherwise use the one-axis construction in the appropriate orientation. -/
theorem exists_band_density_block (f : E → A) (g : E → B) (active : S.Nonempty)
    (first : BandLimit S f D) (second : BandLimit S g D) :
    ∃ V ⊆ S, V.Nonempty ∧ ProjectionWeakUniform V f 64 ∧ ProjectionWeakUniform V g 64 ∧
      BandDensity D S V f ∧ BandDensity D S V g := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let L := S.filter fun x => (S.image f).card * projectionFiberCard S f (f x) ≤ 8*S.card
    let R := S.filter fun x => (S.image g).card * projectionFiberCard S g (g x) ≤ 8*S.card
    by_cases left : S.card ≤ 4*L.card
    · exact one_bounded_axis f g active second (filter_subset _ _) left (fun _ h => (mem_filter.mp h).2)
    by_cases right : S.card ≤ 4*R.card
    · obtain ⟨V,sub,hit,wg,wf,dg,df⟩ :=
        one_bounded_axis g f active first (filter_subset _ _) right (fun _ h => (mem_filter.mp h).2)
      exact ⟨V,sub,hit,wf,wg,df,dg⟩
    let H := S \ (L ∪ R)
    have sub : H ⊆ S := sdiff_subset
    have mass : S.card ≤ 2*H.card := by
      have eq : H.card+(L ∪ R).card = S.card :=
        card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have := card_union_le L R
      omega
    have hit : H.Nonempty := card_pos.mp (by have := card_pos.mpr active; omega)
    have hf : 8*(H.image f).card ≤ (S.image f).card := high_support active (fun x h =>
      lt_of_not_ge fun le => (mem_sdiff.mp h).2 (mem_union_left _
        (mem_filter.mpr ⟨sub h,le⟩)))
    have hg : 8*(H.image g).card ≤ (S.image g).card := high_support active (fun x h =>
      lt_of_not_ge fun le => (mem_sdiff.mp h).2 (mem_union_right _
        (mem_filter.mpr ⟨sub h,le⟩)))
    have strict : H ⊂ S := by
      refine ⟨sub,fun back => ?_⟩
      have eq := Subset.antisymm sub back
      rw [eq] at hf
      have := card_pos.mpr (active.image f)
      omega
    have scale (a b : ℕ) (small : 8*a ≤ b) : S.card*a ≤ H.card*b := calc
      _ ≤ 2*H.card*a := Nat.mul_le_mul_right _ mass
      _ = H.card*(2*a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨V,inside,vp,wf,wg,df,dg⟩ := ih H strict hit
      (first.restrict sub hit (scale _ _ hf)) (second.restrict sub hit (scale _ _ hg))
    exact ⟨V,inside.trans sub,vp,wf,wg,density_trans hit (scale _ _ hf) df,
      density_trans hit (scale _ _ hg) dg⟩

/-- A single logarithm suffices in both means. If neither low side
carries a quarter, the remaining incidence set improves both means.
Otherwise use the one-axis construction in the appropriate orientation. -/
theorem exists_log_density_block (f : E → A) (g : E → B) (active : S.Nonempty) :
    ∃ V ⊆ S, V.Nonempty ∧ ProjectionWeakUniform V f 64 ∧ ProjectionWeakUniform V g 64 ∧
      LogBlockDensity S V f ∧ LogBlockDensity S V g := by
  exact exists_band_density_block (D := S.card) f g active (.inl le_rfl) (.inl le_rfl)

end OnlineReachabilityPreservers
