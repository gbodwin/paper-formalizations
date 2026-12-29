import ReachabilityPreservers

/- Section 4.2, Lemma 4. A path label stores its starting point and direction. -/
namespace ReachabilityPreservers.Torus
open Finset
noncomputable section
abbrev Vec := ℤ × ℤ
abbrev Label := Vec × Vec

def dot (x y : Vec) := x.1*y.1 + x.2*y.2
def norm (x : Vec) := dot x x
def plus (x y : Vec) : Vec := (x.1+y.1,x.2+y.2)
def wrap (h w : ℕ) (v : Vec) : Vec := (v.1 % (h : ℤ),v.2 % (w : ℤ))
def move (h w : ℕ) (v b : Vec) := wrap h w (plus v b)
def coord (h : ℕ) := (range h).image (fun i : ℕ => (i : ℤ))
def torus (h w : ℕ) := coord h ×ˢ coord w
def paths (h w : ℕ) (C : Finset Vec) := torus h w ×ˢ C

structure VectorOK (r : ℕ) (c : Vec) : Prop where
  pos : 0 < c.1
  left : c.1 ≤ 2*c.2
  right : c.2 ≤ 2*c.1
  radius : norm c ≤ (r : ℤ)^2

structure Data (h w l r : ℕ) (C : Finset Vec) : Prop where
  layers : 0 < l
  radius : 0 < r
  gap : 3*l*r < h
  shape : h ≤ w
  vectors : ∀ c ∈ C, VectorOK r c
  strict : ∀ c ∈ C, ∀ d ∈ C, d ≠ c → dot c d < norm c

def Similar (h w : ℕ) (p q : Label) : Prop :=
  p.2 = q.2 ∧ ∃ b, dot p.2 b = 0 ∧ 16*norm b ≤ (w : ℤ)^2 ∧ move h w p.1 b = q.1

variable {h w l r : ℕ} {C : Finset Vec} {p q s : Label} {c v : Vec}

theorem VectorOK.box (a : VectorOK r c) :
    0 < c.1 ∧ c.1 ≤ r ∧ 0 < c.2 ∧ c.2 ≤ r := by
  have t := a.radius
  unfold norm dot at t
  have x := a.pos
  have y := a.left
  refine ⟨x,?_,by omega,?_⟩ <;> nlinarith [sq_nonneg c.1, sq_nonneg c.2]

theorem mem_coord {z : ℤ} : z ∈ coord h ↔ 0 ≤ z ∧ z < h := by
  constructor
  · intro e
    obtain ⟨i,m,rfl⟩ := mem_image.mp e
    exact ⟨by omega,by have := mem_range.mp m;omega⟩
  · rintro ⟨a,b⟩
    exact mem_image.mpr ⟨z.toNat,mem_range.mpr (by omega),by simp [a]⟩

theorem coord_size (h : ℕ) : (coord h).card = h := by
  unfold coord
  rw [card_image_of_injOn,card_range]
  intro i _ j _ e
  exact Int.ofNat_inj.mp e

theorem paths_card (h w : ℕ) (C : Finset Vec) : (paths h w C).card = h*w*C.card := by
  simp [paths,torus,card_product,coord_size]

theorem canonical (m : v ∈ torus h w) : wrap h w v = v := by
  obtain ⟨a,b⟩ := mem_product.mp m
  rw [wrap,Int.emod_eq_of_lt (mem_coord.mp a).1 (mem_coord.mp a).2,
    Int.emod_eq_of_lt (mem_coord.mp b).1 (mem_coord.mp b).2]

theorem wrapped (a : 0 < h) (b : 0 < w) (v : Vec) : wrap h w v ∈ torus h w := by
  have x : (0 : ℤ) < h := by omega
  have y : (0 : ℤ) < w := by omega
  exact mem_product.mpr ⟨mem_coord.mpr ⟨Int.emod_nonneg _ x.ne',Int.emod_lt_of_pos _ x⟩,
    mem_coord.mpr ⟨Int.emod_nonneg _ y.ne',Int.emod_lt_of_pos _ y⟩⟩

theorem compose (h w : ℕ) (v b d : Vec) :
    move h w (move h w v b) d = move h w v (plus b d) := by
  simp [move,wrap,plus,Int.emod_add_emod,add_assoc]

theorem nowrap {x y m : ℤ} (a : x % m = y % m) (b : x-y < m) (c : y-x < m) : x = y := by
  have e := Int.emod_add_mul_ediv (x-y) m
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp a,zero_add] at e
  have d : 0 < m := by omega
  rcases lt_trichotomy ((x-y)/m) 0 with t|t|t
  · have z := mul_le_mul_of_nonneg_left (show (x-y)/m ≤ -1 by omega) d.le
    rw [e] at z
    omega
  · rw [t,mul_zero] at e
    omega
  · have z := mul_le_mul_of_nonneg_left (show 1 ≤ (x-y)/m by omega) d.le
    rw [e] at z
    omega

def perp (c : Vec) (i : ℤ) : Vec := (-i*c.2,i*c.1)
def shift (h w : ℕ) (p : Label) (i : ℤ) : Label := (move h w p.1 (perp p.2 i),p.2)

theorem shift_add (h w : ℕ) (p : Label) (i j : ℤ) :
    shift h w (shift h w p i) j = shift h w p (i+j) := by
  have e : plus (perp p.2 i) (perp p.2 j) = perp p.2 (i+j) := by
    ext <;> simp [plus,perp] <;> ring
  simp [shift,compose,e]

theorem shift_zero (m : p ∈ paths h w C) : shift h w p 0 = p := by
  simpa [shift,perp,move,plus] using
    congrArg (fun x => (x,p.2)) (canonical (mem_product.mp m).1)

def span (w r : ℕ) := (w-1)/(8*r)+1
def block (h w r : ℕ) (p : Label) :=
  (range (span w r)).image (fun i : ℕ => shift h w p (i : ℤ))

theorem span_spec (pw : 0 < w) (pr : 0 < r) :
    8*r*(span w r-1) < w ∧ w ≤ 8*r*span w r := by
  have a := Nat.mul_div_le (w-1) (8*r)
  have b := Nat.lt_div_mul_add (a := w-1) (show 0 < 8*r by omega)
  unfold span
  rw [Nat.add_sub_cancel,Nat.mul_succ,mul_comm (8*r) ((w-1)/(8*r))]
  rw [mul_comm (8*r)] at a
  omega

theorem short (pw : 0 < w) (pr : 0 < r) {i : ℕ} (t : i < span w r) :
    8*(i : ℤ)*r < w := by
  have a := (Nat.mul_le_mul_left (8*r) (show i ≤ span w r - 1 by omega)).trans_lt
    (span_spec pw pr).1
  rw [mul_right_comm] at a
  exact_mod_cast a

theorem block_self (m : p ∈ paths h w C) : p ∈ block h w r p :=
  mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),by simpa using shift_zero m⟩

theorem block_sub (hh : 0 < h) (ww : 0 < w) (m : p ∈ paths h w C) :
    block h w r p ⊆ paths h w C := by
  intro a z
  obtain ⟨i,_,rfl⟩ := mem_image.mp z
  exact mem_product.mpr ⟨wrapped hh ww _,(mem_product.mp m).2⟩

theorem block_card (pw : 0 < w) (pr : 0 < r) (a : VectorOK r p.2) :
    (block h w r p).card = span w r := by
  unfold block
  rw [card_image_of_injOn,card_range]
  intro i m j n e
  have x := short pw pr (mem_range.mp m)
  have y := short pw pr (mem_range.mp n)
  obtain ⟨g,f,_⟩ := a.box
  have u : (p.1.2 + i*p.2.1) % (w : ℤ) = (p.1.2 + j*p.2.1) % (w : ℤ) :=
    congrArg (fun t : Label => t.1.2) e
  have hi : 0 ≤ (i : ℤ) := by omega
  have hj : 0 ≤ (j : ℤ) := by omega
  have z := nowrap u (by nlinarith) (by nlinarith)
  exact Int.ofNat_inj.mp (mul_right_cancel₀ g.ne' (add_left_cancel z))

def Meets (h w r : ℕ) (p s : Label) :=
  ∃ z, z ∈ block h w r p ∧ z ∈ block h w r s

theorem offset (m : p ∈ paths h w C) (e : Meets h w r p s) :
    ∃ i : ℤ, -(↑(span w r-1 : ℕ) : ℤ) ≤ i ∧ i ≤ ↑(span w r-1 : ℕ) ∧
      p = shift h w s i := by
  obtain ⟨z,u,v⟩ := e
  obtain ⟨a,t,rfl⟩ := mem_image.mp u
  obtain ⟨b,x,y⟩ := mem_image.mp v
  have ha := mem_range.mp t
  have hb := mem_range.mp x
  refine ⟨(b : ℤ)-a,by omega,by omega,?_⟩
  rw [sub_eq_add_neg,← shift_add,y,shift_add,add_neg_cancel,shift_zero m]

theorem members (pw : 0 < w) (pr : 0 < r) (a : VectorOK r s.2)
    (m : p ∈ paths h w C) (n : q ∈ paths h w C)
    (e : Meets h w r p s) (f : Meets h w r q s) :
    Similar h w p q := by
  obtain ⟨i,li,ui,ei⟩ := offset m e
  obtain ⟨j,lj,uj,ej⟩ := offset n f
  have step : shift h w p (j-i) = q := by rw [ei,ej,shift_add,show i+(j-i)=j by ring]
  refine ⟨by have t := congrArg Prod.snd step;exact t,perp p.2 (j-i),by simp [perp,dot];ring,
    ?_,congrArg Prod.fst step⟩
  let b : ℤ := ↑(span w r-1 : ℕ)
  have k : 8*b*r < (w : ℤ) := short pw pr (i := span w r-1)
    (by unfold span;exact Nat.lt_succ_self _)
  have d1 := mul_le_mul_of_nonneg_right (show j-i ≤ 2*b by unfold b;omega)
    (show 0 ≤ (r : ℤ) by omega)
  have d2 := mul_le_mul_of_nonneg_right (show i-j ≤ 2*b by unfold b;omega)
    (show 0 ≤ (r : ℤ) by omega)
  have u : 0 ≤ (w : ℤ) - 4*(j-i)*r := by linarith
  have v : 0 ≤ (w : ℤ) + 4*(j-i)*r := by linarith
  have normId : norm (perp p.2 (j-i)) = (j-i)^2*norm s.2 := by
    rw [ei]
    simp [norm,dot,perp,shift]
    ring
  rw [normId]
  linarith [mul_nonneg u v,mul_le_mul_of_nonneg_left a.radius (sq_nonneg (j-i))]

/-- A label of an original run must stay with its original center. -/
structure Partition (h w r : ℕ) (C : Finset Vec) where
  centers : Finset Label
  owner : Label → Label
  sub : centers ⊆ paths h w C
  packed : (centers : Set Label).PairwiseDisjoint (block h w r)
  maps : ∀ p ∈ paths h w C, owner p ∈ centers
  stays : ∀ s ∈ centers, ∀ p ∈ block h w r s, owner p = s
  meets : ∀ p ∈ paths h w C, Meets h w r p (owner p)

theorem maximal {F : Finset Label} (sub : F ⊆ paths h w C)
    (pack : (F : Set Label).PairwiseDisjoint (block h w r)) :
    ∃ A : Finset Label, F ⊆ A ∧ A ⊆ paths h w C ∧
      (A : Set Label).PairwiseDisjoint (block h w r) ∧
      ∀ p ∈ paths h w C, ∃ s ∈ A, Meets h w r p s := by
  classical
  let X := (paths h w C).powerset.filter fun A => F ⊆ A ∧
    (A : Set Label).PairwiseDisjoint (block h w r)
  have ini : F ∈ X := mem_filter.mpr ⟨mem_powerset.mpr sub,by rfl,pack⟩
  obtain ⟨A,a,b⟩ := exists_max_image X Finset.card ⟨F,ini⟩
  obtain ⟨x,y,z⟩ := mem_filter.mp a
  refine ⟨A,y,mem_powerset.mp x,z,?_⟩
  intro p m
  by_contra! noMeet
  have d (s) (l : s ∈ A) : Disjoint (block h w r p) (block h w r s) :=
    disjoint_left.mpr fun u i j => noMeet s l ⟨u,i,j⟩
  have no : p ∉ A := fun g => noMeet p g ⟨p,block_self m,block_self m⟩
  have u : insert p A ∈ X := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset m (mem_powerset.mp x)),
      y.trans (subset_insert _ _),?_⟩
    intro i ai j aj ne
    change i ∈ insert p A at ai
    change j ∈ insert p A at aj
    rcases mem_insert.mp ai with rfl|m1 <;> rcases mem_insert.mp aj with rfl|m2
    · exact (ne rfl).elim
    · exact d _ m2
    · exact (d _ m1).symm
    · exact z m1 m2 ne
  have v := b _ u
  rw [card_insert_of_notMem no] at v
  omega

theorem extend {F : Finset Label} (sub : F ⊆ paths h w C)
    (pack : (F : Set Label).PairwiseDisjoint (block h w r)) :
    ∃ D : Partition h w r C, F ⊆ D.centers := by
  classical
  obtain ⟨A,y,x,z,m⟩ := maximal sub pack
  have ex (p : Label) : ∃ s, (p ∈ paths h w C → s ∈ A ∧ Meets h w r p s) ∧
      ∀ t ∈ A, p ∈ block h w r t → s = t := by
    by_cases e : ∃ t ∈ A, p ∈ block h w r t
    · obtain ⟨s,a,b⟩ := e
      refine ⟨s,fun u => ⟨a,p,block_self u,b⟩,?_⟩
      intro t v g
      exact Classical.byContradiction fun ne => disjoint_left.mp (z a v ne) b g
    · push Not at e
      by_cases k : p ∈ paths h w C
      · obtain ⟨s,a,b⟩ := m p k
        exact ⟨s,fun _ => ⟨a,b⟩,fun t g j => (e _ g j).elim⟩
      · exact ⟨p,fun a => (k a).elim,fun t g j => (e _ g j).elim⟩
  refine ⟨⟨A,fun p => (ex p).choose,x,z,fun p u => ((ex p).choose_spec.1 u).1,
    fun s g p u => (ex p).choose_spec.2 s g u,
    fun p u => ((ex p).choose_spec.1 u).2⟩,y⟩

theorem Partition.similar (D : Partition h w r C) (a : Data h w l r C)
    (m : p ∈ paths h w C) (n : q ∈ paths h w C) (e : D.owner p = D.owner q) :
    Similar h w p q := by
  have t := D.meets p m
  rw [e] at t
  exact members (lt_of_le_of_lt (Nat.zero_le _) a.gap |>.trans_le a.shape)
    a.radius (a.vectors _ (mem_product.mp (D.sub (D.maps q n))).2) m n t (D.meets q n)

theorem Partition.count (D : Partition h w r C) (a : Data h w l r C) :
    D.centers.card*w ≤ 8*r*(paths h w C).card := by
  have x := lt_of_le_of_lt (Nat.zero_le _) a.gap
  have y := x.trans_le a.shape
  have sub : D.centers.biUnion (block h w r) ⊆ paths h w C :=
    biUnion_subset.mpr fun _ m => block_sub x y (D.sub m)
  have v : D.centers.card * span w r ≤ (paths h w C).card := by
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion D.packed]
    have eq (s) (m : s ∈ D.centers) : (block h w r s).card = span w r :=
      block_card y a.radius (a.vectors _ (mem_product.mp (D.sub m)).2)
    rw [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul]
  apply (Nat.mul_le_mul_left _ (span_spec y a.radius).2).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ v

theorem lemma_four (a : Data h w l r C) :
    ∃ D : Partition h w r C, D.centers.card*w ≤ 8*r*(paths h w C).card ∧
      (∀ s ∈ D.centers, D.owner s = s) ∧
      ∀ p ∈ paths h w C, ∀ q ∈ paths h w C, D.owner p = D.owner q → Similar h w p q := by
  obtain ⟨D,_⟩ := extend (r := r) (empty_subset (paths h w C)) (by simp)
  exact ⟨D,D.count a,fun s m => D.stays s m s (block_self (D.sub m)),
    fun _ m _ n e => D.similar a m n e⟩

end
end ReachabilityPreservers.Torus
