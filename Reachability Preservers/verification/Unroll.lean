import Torus

namespace ReachabilityPreservers.Torus
open Finset
noncomputable section
variable {h w l r : ℕ} {C : Finset Vec} {p q s : Label} {c v b d : Vec}

section Geometry
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y u v t a b e f H W L : K}

/-- The coordinate estimate holds even for continuous displacements.
x,y are the two coordinates of the difference of segment points.
a,b are the two coordinates of the difference of the translations. -/
theorem separation (pos : 0 < u) (yp : 0 ≤ v) (cone : v ≤ 2*u)
    (orth : u*x + v*y = 0) (ys : -W ≤ 2*y ∧ 2*y ≤ W)
    (ax : -L ≤ a ∧ a ≤ L) (byd : -L ≤ b ∧ b ≤ L)
    (gap : 3*L < H) (wide : H ≤ W)
    (height : x+a < H → -(x+a) < H → x+a = 0)
    (width : y+b < W → -(y+b) < W → y+b = 0) :
    x+a = 0 ∧ y+b = 0 := by
  have z := width (by linarith) (by linarith)
  have m : u*x = v*b := by rw [show y = -b by linarith] at orth;linarith
  have h := mul_le_mul_of_nonneg_left byd.2 yp
  have g := mul_le_mul_of_nonneg_left byd.1 yp
  have t := mul_le_mul_of_nonneg_right cone (show 0 ≤ L by linarith)
  have up : x ≤ 2*L := le_of_mul_le_mul_left (by linarith) pos
  have lo : -2*L ≤ x := le_of_mul_le_mul_left (by linarith) pos
  exact ⟨height (by linarith) (by linarith),z⟩

theorem segment {m a b : K} (pos : 0 ≤ m) (r : 16*(a*a+b*b) ≤ m^2) :
    -m ≤ 4*b ∧ 4*b ≤ m := by
  have z : (4*b)^2 ≤ m^2 := by nlinarith [sq_nonneg a]
  constructor <;> nlinarith
end Geometry

theorem unroll (a : Data h w l r C) (m : c ∈ C) {b' d' : Vec}
    (o : dot c b = 0) (o' : dot c b' = 0)
    (t : 16*norm b ≤ (w : ℤ)^2) (t' : 16*norm b' ≤ (w : ℤ)^2)
    (u : 0 ≤ d.1 ∧ d.1 ≤ (l : ℤ)*r ∧ 0 ≤ d.2 ∧ d.2 ≤ (l : ℤ)*r)
    (u' : 0 ≤ d'.1 ∧ d'.1 ≤ (l : ℤ)*r ∧ 0 ≤ d'.2 ∧ d'.2 ≤ (l : ℤ)*r)
    (eq : move h w v (plus b d) = move h w v (plus b' d')) :
    plus b d = plus b' d' := by
  have g := a.vectors _ m
  have s := segment (show (0 : ℤ) ≤ w by omega) (a := b.1) (b := b.2) t
  have j := segment (show (0 : ℤ) ≤ w by omega) (a := b'.1) (b := b'.2) t'
  have H : 3*((l : ℤ)*r) < h := by rw [← mul_assoc];exact_mod_cast a.gap
  have W : (h : ℤ) ≤ w := by exact_mod_cast a.shape
  have X := congrArg Prod.fst eq
  have Y := congrArg Prod.snd eq
  simp only [move,wrap,plus] at X Y
  have z := separation (x := b.1-b'.1) (y := b.2-b'.2)
    (a := d.1-d'.1) (b := d.2-d'.2)
    g.pos g.box.2.2.1.le g.right (by unfold dot at o o';linarith)
    (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega) H W
    (by intro a b;have := nowrap X (by omega) (by omega);omega)
    (by intro a b;have := nowrap Y (by omega) (by omega);omega)
  exact Prod.ext (by simp only [plus];omega) (by simp only [plus];omega)

def displacement : List Vec → Vec
  | [] => (0,0)
  | x::xs => plus x (displacement xs)

def allowed (C : Finset Vec) (xs : List Vec) := ∀ x ∈ xs, x ∈ C

theorem displacement_box (a : Data h w l r C) {xs : List Vec} (e : allowed C xs) :
    0 ≤ (displacement xs).1 ∧ (displacement xs).1 ≤ (xs.length : ℤ)*r ∧
    0 ≤ (displacement xs).2 ∧ (displacement xs).2 ≤ (xs.length : ℤ)*r := by
  induction xs with
  | nil => simp [displacement]
  | cons x xs ih =>
    have u := ih (fun d m => e d (List.mem_cons_of_mem _ m))
    have k := (a.vectors _ (e x (List.mem_cons_self ..))).box
    simp only [displacement,plus,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

theorem progress (a : Data h w l r C) (m : c ∈ C) {xs : List Vec} (e : allowed C xs) :
    dot c (displacement xs) ≤ (xs.length : ℤ)*norm c ∧
    (dot c (displacement xs) = (xs.length : ℤ)*norm c → xs = List.replicate xs.length c) := by
  induction xs with
  | nil => simp [displacement,dot]
  | cons x xs ih =>
    obtain ⟨u,z⟩ := ih (fun d t => e d (List.mem_cons_of_mem _ t))
    have eq : dot c (displacement (x::xs)) = dot c x + dot c (displacement xs) := by
      simp only [dot,displacement,plus];ring
    rw [eq,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases d : x = c
    · subst x
      change norm c + _ ≤ _ ∧ (norm c + _ = _ → _)
      exact ⟨by linarith,fun g => by rw [List.replicate_succ];exact congrArg (List.cons c) (z (by linarith))⟩
    · have n := a.strict _ m _ (e _ (List.mem_cons_self ..)) d
      exact ⟨by linarith,fun g => by exfalso;linarith⟩

theorem repeats (l : ℕ) (m : c ∈ C) : allowed C (List.replicate l c) := by
  intro x e
  have t := List.mem_replicate.mp e
  exact t.2.symm ▸ m

theorem goal_weight (l : ℕ) (c : Vec) :
    dot c (displacement (List.replicate l c)) = (l : ℤ)*norm c := by
  induction l with
  | zero => simp [dot,displacement]
  | succ i ih =>
    simp only [dot,norm] at ih
    simp only [List.replicate_succ,displacement,plus,dot,norm,Nat.cast_add,Nat.cast_one]
    linarith

def finish (h w l : ℕ) (p : Label) :=
  move h w p.1 (displacement (List.replicate l p.2))

theorem rigidity (a : Data h w l r C) (m : p ∈ paths h w C) (_n : q ∈ paths h w C)
    (s : Similar h w p q) {xs : List Vec} (e : allowed C xs) (len : xs.length = l)
    (last : move h w q.1 (displacement xs) = finish h w l p) :
    p = q ∧ xs = List.replicate l p.2 := by
  obtain ⟨u,b,o,t,j⟩ := s
  have c := (mem_product.mp m).2
  rw [← j,compose] at last
  let z : Vec := (0,0)
  let v := displacement (List.replicate l p.2)
  have ez : plus z v = v := by simp [plus,z]
  have eq : move h w p.1 (plus b (displacement xs)) = move h w p.1 (plus z v) := by
    rw [ez];exact last
  have b1 := displacement_box a e
  have b2 := displacement_box a (repeats l c)
  rw [len] at b1
  rw [List.length_replicate] at b2
  have d := unroll a c o (b' := z) (by simp [dot,z]) t (by simp [z,norm,dot]) b1 b2 eq
  rw [ez] at d
  have y : dot p.2 (displacement xs) = (xs.length : ℤ)*norm p.2 := by
    rw [len,← goal_weight,← show plus b (displacement xs) = displacement (List.replicate l p.2) from d]
    unfold dot at o
    simp only [plus,dot]
    linarith
  have r := (progress a c e).2 y
  rw [len] at r
  rw [r] at d
  have t1 := congrArg Prod.fst d
  have t2 := congrArg Prod.snd d
  simp only [plus,v] at t1 t2
  have bz : b = (0,0) := Prod.ext (by simp;omega) (by simp;omega)
  rw [bz,move,show plus p.1 (0,0) = p.1 by simp [plus],canonical (mem_product.mp m).1] at j
  exact ⟨Prod.ext j u,r⟩

/-- Source labels and grid vertices are disjoint. Every grid position can be
the i-th point of a path of any fixed allowed direction, by translation. -/
abbrev Node := Sum Label (Vec × ℕ)
def src (p : Label) : Node := .inl p
def grid (v : Vec) (i : ℕ) : Node := .inr (v,i)

def edges (D : Partition h w r C) (l : ℕ) : Graph Node :=
  ((paths h w C).image fun p => (src (D.owner p),grid p.1 0)) ∪
  ((paths h w C ×ˢ range l).image fun z =>
    (grid z.1.1 z.2,grid (move h w z.1.1 z.1.2) (z.2+1)))

def Walk (G : Graph Node) : Node → List Node → Node → Prop
  | a, [], b => a = b
  | a, u::us, b => (a,u) ∈ G ∧ Walk G u us b

theorem walk_iff (G : Graph Node) (x y : Node) :
    Reach G x y ↔ ∃ L, Walk G x L y := by
  constructor
  · intro a
    have add {b z} (L : List Node) (f : Node) (g : Walk G f L b) (e : (b,z) ∈ G) :
        Walk G f (L ++ [z]) z := by
      induction L generalizing f with
      | nil => change f = b at g;subst f;exact ⟨e,rfl⟩
      | cons u us ih =>
        rw [Walk] at g
        exact ⟨g.1,ih u g.2⟩
    induction a with
    | refl => exact ⟨[],rfl⟩
    | tail _ e ih =>
      obtain ⟨L,g⟩ := ih
      exact ⟨_,add L _ g e⟩
  · rintro ⟨L,a⟩
    induction L generalizing x with
    | nil => change x = y at a;rw [a]
    | cons u us ih =>
      rw [Walk] at a
      exact (show Reach G x u from .tail .refl a.1).trans (ih u a.2)

def follow (h w : ℕ) : Vec → ℕ → List Vec → List Node
  | _, _, [] => []
  | v, i, x::xs =>
    grid (move h w v x) (i+1) :: follow h w (move h w v x) (i+1) xs

variable (D : Partition h w r C)

theorem grid_next {i : ℕ} {u : Node}
    (e : (grid v i,u) ∈ edges D l) :
    ∃ x ∈ C, u = grid (move h w v x) (i+1) := by
  rcases mem_union.mp e with g|g
  · obtain ⟨p,_,z⟩ := mem_image.mp g
    simp [src,grid] at z
  · obtain ⟨⟨⟨y,x⟩,j⟩,m,t⟩ := mem_image.mp g
    have z := (mem_product.mp (mem_product.mp m).1).2
    simp only [Prod.mk.injEq,grid,Sum.inr.injEq] at t
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := t
    exact ⟨x,z,rfl⟩

theorem source_next {u : Node} (e : (src s,u) ∈ edges D l) :
    ∃ q ∈ paths h w C, D.owner q = s ∧ u = grid q.1 0 := by
  rcases mem_union.mp e with g|g
  · obtain ⟨p,m,z⟩ := mem_image.mp g
    simp only [Prod.mk.injEq,src,Sum.inl.injEq] at z
    exact ⟨p,m,z.1,z.2.symm⟩
  · obtain ⟨p,_,z⟩ := mem_image.mp g
    simp [src,grid] at z

theorem decode (a : Data h w l r C) {i j : ℕ} {L : List Node} {y : Vec}
    (m : v ∈ torus h w) (e : Walk (edges D l) (grid v i) L (grid y j)) :
    ∃ xs, allowed C xs ∧ i+xs.length = j ∧
      move h w v (displacement xs) = y ∧ L = follow h w v i xs := by
  induction L generalizing i v with
  | nil =>
    simp only [Walk,grid,Sum.inr.injEq,Prod.mk.injEq] at e
    exact ⟨[],by simp [allowed],e.2,by simpa [move,displacement,plus] using (canonical m).trans e.1,rfl⟩
  | cons u us ih =>
    rw [Walk] at e
    obtain ⟨x,k,rfl⟩ := grid_next D e.1
    have b := lt_of_le_of_lt (Nat.zero_le _) a.gap
    obtain ⟨xs,g,d,t,hx⟩ := ih (v := move h w v x) (wrapped b (b.trans_le a.shape) _) e.2
    rw [compose] at t
    refine ⟨x::xs,?_,by rw [List.length_cons];omega,t,by rw [follow,hx]⟩
    intro z q
    rcases List.mem_cons.mp q with rfl|q
    · exact k
    · exact g _ q

theorem realize (a : Data h w l r C) {i : ℕ} {xs : List Vec} (m : v ∈ torus h w)
    (e : allowed C xs) (d : i+xs.length ≤ l) :
    Walk (edges D l) (grid v i) (follow h w v i xs)
      (grid (move h w v (displacement xs)) (i+xs.length)) := by
  induction xs generalizing v i with
  | nil => simp [Walk,follow,move,displacement,plus,canonical m]
  | cons x xs ih =>
    rw [List.length_cons] at d
    have b := lt_of_le_of_lt (Nat.zero_le _) a.gap
    have u := ih (v := move h w v x) (i := i+1) (wrapped b (b.trans_le a.shape) _)
      (fun y z => e _ (List.mem_cons_of_mem _ z)) (by omega)
    rw [compose] at u
    rw [follow,Walk,List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega]
    refine ⟨mem_union_right _ (mem_image.mpr ⟨((v,x),i),mem_product.mpr
      ⟨mem_product.mpr ⟨m,e _ (List.mem_cons_self ..)⟩,mem_range.mpr (by omega)⟩,rfl⟩),u⟩

def extended (h w l : ℕ) (p : Label) :=
  grid p.1 0 :: follow h w p.1 0 (List.replicate l p.2)

/-- Equality of entire vertex sequences for the extended critical path. -/
theorem lemma_five (a : Data h w l r C) (m : p ∈ paths h w C) (L : List Node) :
    Walk (edges D l) (src (D.owner p)) L (grid (finish h w l p) l) ↔
    L = extended h w l p := by
  constructor
  · intro e
    cases L with
    | nil => simp [Walk,grid,src] at e
    | cons u us =>
      rw [Walk] at e
      obtain ⟨q,n,s,rfl⟩ := source_next D e.1
      obtain ⟨xs,g,len,z,t⟩ := decode D a (mem_product.mp n).1 e.2
      rw [zero_add] at len
      obtain ⟨rfl,rfl⟩ := rigidity a m n (D.similar a m n s.symm) g len z
      rw [t];rfl
  · rintro rfl
    rw [extended,Walk]
    refine ⟨mem_union_left _ (mem_image_of_mem _ m),?_⟩
    have t := realize D a (i := 0) (mem_product.mp m).1
      (repeats l (mem_product.mp m).2) (by simp)
    simpa only [List.length_replicate,zero_add,finish] using t

theorem critical (a : Data h w l r C) (m : p ∈ paths h w C) (L : List Node) :
    Walk (edges D l) (grid p.1 0) L (grid (finish h w l p) l) ↔
    L = follow h w p.1 0 (List.replicate l p.2) := by
  have t := lemma_five D a m (grid p.1 0 :: L)
  rw [Walk,extended,List.cons.injEq] at t
  have e : (src (D.owner p),grid p.1 0) ∈ edges D l := mem_union_left _ (mem_image_of_mem _ m)
  simpa only [e,true_and] using t

def criticalArc (h w : ℕ) (p : Label) (i : ℕ) :=
  (grid (finish h w i p) i,grid (finish h w (i+1) p) (i+1))

theorem finish_step (h w i : ℕ) (p : Label) :
    finish h w (i+1) p = move h w (finish h w i p) p.2 := by
  simp only [finish,List.replicate_succ,displacement,compose]
  congr 1
  ext <;> simp [plus,add_comm]

theorem all_grid_edges (a : Data h w l r C) :
    edges D l = ((paths h w C).image fun p => (src (D.owner p),grid p.1 0)) ∪
       ((paths h w C ×ˢ range l).image fun z => criticalArc h w z.1 z.2) := by
  have hh := lt_of_le_of_lt (Nat.zero_le _) a.gap
  have ww := hh.trans_le a.shape
  unfold edges
  congr 1
  apply Subset.antisymm
  · intro e m
    obtain ⟨⟨⟨v,c⟩,i⟩,z,rfl⟩ := mem_image.mp m
    obtain ⟨u,b⟩ := mem_product.mp z
    obtain ⟨v0,cm⟩ := mem_product.mp u
    let d := displacement (List.replicate i c)
    let x := move h w v (-d.1,-d.2)
    have f : finish h w i (x,c) = v := by
      change move h w (move h w v (-d.1,-d.2)) d = v
      rw [compose,move,show plus v (plus (-d.1,-d.2) d) = v by simp [plus]]
      exact canonical v0
    refine mem_image.mpr ⟨((x,c),i),mem_product.mpr
      ⟨mem_product.mpr ⟨wrapped hh ww _,cm⟩,b⟩,?_⟩
    simp only [criticalArc,finish_step,f]
  · intro e m
    obtain ⟨⟨p,i⟩,z,rfl⟩ := mem_image.mp m
    obtain ⟨u,b⟩ := mem_product.mp z
    refine mem_image.mpr ⟨((finish h w i p,p.2),i),mem_product.mpr
      ⟨mem_product.mpr ⟨wrapped hh ww _,(mem_product.mp u).2⟩,b⟩,?_⟩
    simp only [criticalArc,finish_step]

theorem combined (a : Data h w l r C) :
    ∃ B : Partition h w r C, B.centers.card*w ≤ 8*r*(paths h w C).card ∧
      ∀ p ∈ paths h w C, ∃! L,
        Walk (edges B l) (src (B.owner p)) L (grid (finish h w l p) l) := by
  obtain ⟨B,x,_⟩ := lemma_four a
  exact ⟨B,x,fun p m => ⟨extended h w l p,(lemma_five B a m _).mpr rfl,
    fun L u => (lemma_five B a m L).mp u⟩⟩

end
end ReachabilityPreservers.Torus
