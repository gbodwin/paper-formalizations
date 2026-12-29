import WeightedAdditive

/-! Weighted Additive Spanners v5, pages 4–7. Distinguish all external
incidences from the selected incidences in the majority argument. -/
open Finset
open scoped Classical
noncomputable section
namespace WA.Neighborhood

/-- The arbitrary choices of page 4, without a weight test. -/
def ArbitraryInit {V : Type} [Fintype V] (G : Graph V) (F : Ed V) (d : ℕ) :=
  ∃ R : V → Finset V, (∀ u, R u ⊆ nbr G.E u ∧ #(R u) ≤ d ∧
    ∀ v ∈ nbr G.E u, v ∉ R u → #(R u) = d) ∧
    F = univ.biUnion (fun u => (R u).image fun v => s(u,v))

inductive Node (b m d : ℕ) where
  | point (k : Fin (b+1)) (i : Fin (m+1))
  | hub (k : Fin (b+1)) (j : Fin d)
deriving Fintype

open Node
variable {b m d : ℕ}
local notation "K" => Fin (b+1)
local notation "I" => Fin (m+1)
local notation "U" => Node b m d

/-- Adjacent blocks are joined by a bridge. A block is a unit path
and all edges from its points to its own private hubs. -/
inductive Link : U → U → Prop where
  | spoke (k : K) (i : I) (j : Fin d) : Link (hub k j) (point k i)
  | step (k : K) (i : Fin m) : Link (point k i.castSucc) (point k i.succ)
  | bridge (k : Fin b) : Link (point k.castSucc (Fin.last m)) (point k.succ 0)

def len : U → U → ℝ
  | point k _, point l _ => if k = l then 1 else (m:ℝ)+2
  | _, _ => (m:ℝ)+1

theorem sym (x y : U) : len x y = len y x := by
  cases x <;> cases y <;> simp [len,eq_comm]

def graph (b m d : ℕ) : Graph (Node b m d) where
  E := undirected (@Link b m d)
  w := Sym2.lift ⟨len,sym⟩
  W := if b = 0 then (m:ℝ)+1 else (m:ℝ)+2
  nonneg := by split <;> positivity
  pos := every_edge (by
    intro x y _
    change 0 < len x y
    cases x <;> cases y <;> simp [len] <;> (try split) <;> positivity)
  bound := every_edge (by
    intro x y e
    change len x y ≤ _
    cases e with
    | step => simp [len]; split <;> linarith
    | spoke => simp only [len]; split <;> linarith
    | bridge k =>
      have hb : b ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)
      rw [ite_eq_right hb]
      simp only [len]; split <;> linarith)

local notation "G" => graph b m d

def row (k : K) : Finset U := univ.image (point k)
def spokes (k : K) : Finset U := univ.image (hub k)
def points (b m d : ℕ) : Finset (Node b m d) := univ.biUnion row

theorem row_card (k : K) : #(@row b m d k) = m+1 := by
  have inj : Function.Injective (point (m:=m) (d:=d) k) := fun _ _ h => by simpa using h
  rw [row,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem spokes_card (k : K) : #(@spokes b m d k) = d := by
  have inj : Function.Injective (hub (m:=m) (d:=d) k) := fun _ _ h => by simpa using h
  rw [spokes,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

@[simp] theorem point_mem (k : K) (i : I) : point k i ∈ points b m d :=
  mem_biUnion.mpr ⟨k,mem_univ _,mem_image_of_mem _ (mem_univ i)⟩

@[simp] theorem hub_out (k : K) (j : Fin d) : hub k j ∉ points b m d := by
  simp [points,row]

theorem hub_neighbors (k : K) (j : Fin d) : nbr (G).E (hub k j) = row k := by
  ext x
  rw [mem_nbr,graph]
  simp only [mem_undirected]
  constructor
  · rintro (h|h)
    · cases h; simp [row]
    · cases h
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact .inl (.spoke k i j)

theorem spoke_edge (k : K) (i : I) (j : Fin d) : s(point k i,hub k j) ∈ (G).E :=
  mem_undirected.mpr (.inr (.spoke k i j))

theorem step_edge (k : K) (i : Fin m) :
    s(point k i.castSucc,point k i.succ) ∈ (G).E :=
  mem_undirected.mpr (.inl (.step k i))

theorem bridge_edge (k : Fin b) :
    s(point k.castSucc (Fin.last m),point k.succ 0) ∈ (G).E :=
  mem_undirected.mpr (.inl (.bridge k))

def base {m : ℕ} (k : K) : ℝ := (k.val:ℝ)*(2*(m:ℝ)+2)
def label : U → ℝ
  | point k i => base (m:=m) k + i.val
  | hub k _ => base (m:=m) k

theorem next (k : Fin b) : base (m:=m) k.succ = base (m:=m) k.castSucc + 2*m + 2 := by
  simp [base]; ring

theorem lip : ∀ x y, s(x,y) ∈ (G).E → label y ≤ label x + (G).w s(x,y) := by
  have both (x y : U) (h : Link x y) :
      label y ≤ label x + len x y ∧ label x ≤ label y + len x y := by
    cases h with
    | spoke k i j =>
      have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      simp only [label,len]; constructor <;> linarith
    | step k i =>
      simp [label,len]; try constructor <;> linarith
    | bridge k =>
      have h : k.castSucc ≠ k.succ := fun e => by have := congrArg Fin.val e; simp at this
      simp [label,len,h,next]; try constructor <;> linarith
  intro x y h
  change label y ≤ label x + len x y
  rcases mem_undirected.mp h with h|h
  · exact (both _ _ h).1
  rw [sym]
  exact (both _ _ h).2

variable {F : Ed (Node b m d)} {r : ℕ}

theorem rowWalk (k : K)
    (h : ∀ i : Fin m, miss F s(point k i.castSucc,point k i.succ) = r) (i : I) :
    ∃ A Z, Path G F (point k 0) (point k i) (i.val:ℝ) (i.val*r) A Z ∧
      Z = (row k).filter (fun v => ∃ j : I, j ≤ i ∧ v = point k j) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨∅,{point k 0},by simpa using (@Path.nil U G F (point k 0)),?_⟩
    ext v
    simp [row]
    rintro rfl
    exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨A,Z,p,rfl⟩ := ih
    have e : Path G F (point k i.castSucc) (point k i.succ) _ _ _ _ := Path.single (F:=F) (step_edge (b:=b) (d:=d) k i)
    rw [h i] at e
    have a := p.append e
    have wt : (G).w s(point k i.castSucc,point k i.succ) = 1 := ite_eq_left rfl
    rw [wt] at a
    rw [Fin.val_succ,Nat.cast_succ,Nat.succ_mul]
    refine ⟨_,_,a,?_⟩
    ext v
    simp only [mem_union,mem_filter,mem_insert,mem_singleton]
    have vi : i.succ.val = i.castSucc.val + 1 := rfl
    constructor
    · rintro (⟨hv,j,hj,rfl⟩|rfl|rfl)
      · exact ⟨hv,j,by omega,rfl⟩
      · exact ⟨mem_image_of_mem _ (mem_univ i.castSucc),i.castSucc,by omega,rfl⟩
      · exact ⟨mem_image_of_mem _ (mem_univ i.succ),i.succ,le_rfl,rfl⟩
    · rintro ⟨hv,j,hj,rfl⟩
      by_cases eq : j = i.succ
      · exact .inr (.inr (by rw [eq]))
      exact .inl ⟨hv,j,by omega,rfl⟩

theorem fullRow (k : K)
    (h : ∀ i : Fin m, miss F s(point k i.castSucc,point k i.succ) = r) :
    ∃ A, Path G F (point k 0) (point k (Fin.last m)) (m:ℝ) (m*r) A (row k) := by
  obtain ⟨A,Z,p,rfl⟩ := rowWalk k h (Fin.last m)
  have eq : (@row b m d k).filter (fun v => ∃ j : I, j ≤ Fin.last m ∧ v = point k j) = row k := by
    apply filter_true_of_mem
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,Fin.le_last _,rfl⟩
  rw [eq] at p
  exact ⟨A,p⟩

theorem blocks (h : ∀ k : K, ∀ i : Fin m,
    miss F s(point k i.castSucc,point k i.succ) = 0)
    (omitBridge : ∀ k : Fin b, s(point k.castSucc (Fin.last m),point k.succ 0) ∉ F)
    (k : K) :
    ∃ A Z, Path G F (point 0 0) (point k (Fin.last m))
      (base (m:=m) k + m) k.val A Z ∧ Z ⊆ points b m d ∧
      ∀ l : K, l ≤ k → row l ⊆ Z := by
  induction k using Fin.induction with
  | zero =>
    obtain ⟨A,p⟩ := fullRow 0 (h 0)
    refine ⟨_,_,by simpa [base] using p,?_,?_⟩
    · exact subset_biUnion_of_mem row (mem_univ _)
    · intro l hl
      have eq : l = 0 := by simpa using hl
      rw [eq]
  | succ k ih =>
    obtain ⟨A,Z,p,hz,all⟩ := ih
    obtain ⟨B,u⟩ := fullRow _ (h k.succ)
    have e : Path G F (point k.castSucc (Fin.last m)) (point k.succ 0) _ _ _ _ := Path.single (F:=F) (bridge_edge (m:=m) (d:=d) k)
    have ne : k.castSucc ≠ k.succ := fun eq => by have := congrArg Fin.val eq; simp at this
    have wt : (G).w s(point k.castSucc (Fin.last m),point k.succ 0) = (m:ℝ)+2 := ite_eq_right ne
    rw [wt,miss,ite_eq_right (omitBridge k)] at e
    have a := (p.append e).append u
    rw [Nat.mul_zero,Nat.add_zero (k.castSucc.val+1),show base (m:=m) k.castSucc + m + (m+2) + m =
      base (m:=m) k.succ + m by rw [next]; ring] at a
    refine ⟨_,_,a,union_subset (union_subset hz ?_) (subset_biUnion_of_mem row (mem_univ _)),?_⟩
    · exact insert_subset (point_mem _ _) (singleton_subset_iff.mpr (point_mem _ _))
    intro l hl
    by_cases eq : l = k.succ
    · rw [eq]; exact subset_union_right
    have vk : k.succ.val = k.castSucc.val + 1 := rfl
    exact (all l (by omega)).trans (subset_union_left.trans subset_union_left)

theorem optimal {A : Ed (Node b m d)} {Z : Finset (Node b m d)} {n : ℕ}
    (p : Path G F (point 0 0) (point (Fin.last b) (Fin.last m))
      (base (m:=m) (Fin.last b) + m) n A Z) :
    Path G F (point 0 0) (point (Fin.last b) (Fin.last m))
      (dist G (point 0 0) (point (Fin.last b) (Fin.last m))) n A Z := by
  have lb := potential label lip (exactRoute ⟨_,p.use p.sub⟩)
  have eq := le_antisymm p.lower (by
    simp only [label,base,Fin.val_zero,Fin.val_last,Nat.cast_zero,zero_mul,zero_add] at lb ⊢
    exact lb)
  rwa [eq]

def selected {V : Type} [Fintype V] (R : V → Finset V) :=
  univ.biUnion (fun u => (R u).image fun v => s(u,v))

theorem chosen {V : Type} [Fintype V] {R : V → Finset V} {x y : V} :
    s(x,y) ∈ selected R ↔ y ∈ R x ∨ x ∈ R y := by
  constructor
  · intro e
    obtain ⟨u,_,h⟩ := mem_biUnion.mp e
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hv
    · exact .inr hv
  rintro (h|h)
  · exact mem_biUnion.mpr ⟨_,mem_univ _,mem_image_of_mem _ h⟩
  rw [Sym2.eq_swap]
  exact mem_biUnion.mpr ⟨_,mem_univ _,mem_image_of_mem _ h⟩

/-- Page 4, Figure 1, with ε = 1. The row has m+1 points.
There are d hubs even when d and m differ. -/
theorem figure1 (m d : ℕ) :
    ∃ (H A : Ed (Node 0 m d)), ArbitraryInit (graph 0 m d) H d ∧
      Path (graph 0 m d) H (point 0 0) (point 0 (Fin.last m))
        (dist (graph 0 m d) (point 0 0) (point 0 (Fin.last m))) m A (row 0) ∧
      #(A \ H) = m ∧ around H (row 0) = spokes 0 ∧ #(around H (row 0)) = d := by
  choose R sub size opt using fun u : Node 0 m d =>
    cheapest (fun _ => (0:ℝ)) (nbr (graph 0 m d).E u) d
  let S : Node 0 m d → Finset (Node 0 m d)
    | point k _ => spokes k
    | hub k j => R (hub k j)
  have init : ArbitraryInit (graph 0 m d) (selected S) d := by
    refine ⟨S,?_,rfl⟩
    intro u
    cases u with
    | point k i =>
      refine ⟨?_,(spokes_card _).le,fun _ _ _ => spokes_card _⟩
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_nbr.mpr (spoke_edge _ _ _)
    | hub k j =>
      exact ⟨sub _,size _,fun v hv ne => (opt _ v hv ne).1⟩
  have only (i : Fin (m+1)) (y : Node 0 m d) : s(point 0 i,y) ∈ selected S ↔ y ∈ spokes 0 := by
    rw [chosen]
    refine or_iff_left_of_imp ?_
    cases y with
    | point l j => simp [S,spokes]
    | hub l j =>
      have eq : l = 0 := Fin.ext (by simp)
      subst l
      simp [S,spokes]
  have h : ∀ i : Fin m, miss (selected S) s(point 0 i.castSucc,point 0 i.succ) = 1 := by
    intro i
    simp [miss,only,spokes]
  obtain ⟨A,p⟩ := fullRow 0 h
  rw [Nat.mul_one] at p
  have path := optimal (b:=0) (m:=m) (d:=d) (F:=selected S) (A:=A) (Z:=row 0) (n:=m)
    (by simpa [base] using p)
  have eq : around (selected S) (row 0) = spokes 0 := by
    ext y
    rw [mem_around]
    constructor
    · rintro ⟨v,hv,e⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact (only _ _).mp e
    · exact fun hy => ⟨point 0 0,mem_image_of_mem _ (mem_univ 0),(only _ _).mpr hy⟩
  exact ⟨_,_,init,path,path.exactCost (tight_dist _ _ _),eq,by rw [eq,spokes_card]⟩

def Picks {V : Type} [Fintype V] (g : Graph V) (D : ℕ) (R : V → Finset V) :=
  ∀ x, R x ⊆ nbr g.E x ∧ #(R x) ≤ D ∧
    ∀ y ∈ nbr g.E x, y ∉ R x → #(R x) = D ∧ ∀ z ∈ R x, g.w s(x,z) ≤ g.w s(x,y)

variable {R : Node b m d → Finset (Node b m d)}

theorem no_cross (h : Picks G d R) {k l : K} (ne : k ≠ l) (i j : I) :
    point l j ∉ R (point k i) := by
  intro bad
  have sub : spokes k ⊆ R (point k i) := by
    intro v hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    by_contra hn
    have w := ((h _).2.2 _ (mem_nbr.mpr (spoke_edge k i t)) hn).2 _ bad
    change len (point k i : U) (point l j) ≤ (m:ℝ)+1 at w
    simp only [len,ne,↓reduceIte] at w
    linarith
  have eq := eq_of_subset_of_card_le sub ((h _).2.1.trans (spokes_card _).ge)
  rw [← eq] at bad
  simp [spokes] at bad

theorem retain_step (h : Picks G d R) (hd : m+1 ≤ d) (k : K) (i : Fin m) :
    point k i.succ ∈ R (point k i.castSucc) := by
  by_contra hn
  obtain ⟨sz,le⟩ := (h _).2.2 _ (mem_nbr.mpr (step_edge k i)) hn
  have sub : R (point k i.castSucc) ⊆ row k := by
    intro v hv
    cases v with
    | point l j =>
      have eq : k = l := by_contra fun ne => no_cross h ne _ _ hv
      subst l
      exact mem_image_of_mem _ (mem_univ _)
    | hub l j =>
      have w := le _ hv
      change (m:ℝ)+1 ≤ len (point k i.castSucc : U) (point k i.succ) at w
      have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
      simp only [len,↓reduceIte] at w
      linarith
  have eq := eq_of_subset_of_card_le sub (by rw [row_card,sz]; exact hd)
  exact hn (eq.symm ▸ mem_image_of_mem _ (mem_univ _))

theorem retain_spokes (h : Picks G d R) (hd : m+1 ≤ d) (k : K) (j : Fin d) :
    R (hub k j) = row k := by
  obtain ⟨sub,_,opt⟩ := h (hub k j)
  rw [hub_neighbors] at sub opt
  refine Subset.antisymm sub ?_
  intro y hy
  by_contra hn
  have eq := eq_of_subset_of_card_le sub (by rw [row_card,(opt y hy hn).1]; exact hd)
  exact hn (eq.symm ▸ hy)

/-- Every external vertex has exactly m+1 neighbors on the geodesic,
counting undirected edges retained by either endpoint. -/
theorem external (h : Picks G d R) (hd : m+1 ≤ d) (z : U) (hz : z ∉ points b m d) :
    z ∈ around (selected R) (points b m d) ∧
    #(nbr (selected R) z ∩ points b m d) = m+1 := by
  cases z with
  | point k i => exact (hz (point_mem _ _)).elim
  | hub k j =>
    have sub : row k ⊆ points b m d := subset_biUnion_of_mem row (mem_univ _)
    have eq : nbr (selected R) (hub k j) = row k := by
      ext y
      rw [mem_nbr,chosen,retain_spokes h hd]
      refine or_iff_left_of_imp ?_
      intro e
      rw [← hub_neighbors k j,mem_nbr,Sym2.eq_swap]
      exact mem_nbr.mp ((h _).1 e)
    refine ⟨mem_around.mpr ⟨point k 0,point_mem _ _,chosen.mpr (.inr ?_)⟩,?_⟩
    · rw [retain_spokes h hd]; exact mem_image_of_mem _ (mem_univ _)
    rw [eq,inter_eq_left.mpr sub,row_card]

theorem averageFailure (b m d : ℕ) (hd : m+1 ≤ d) :
    ∃ (H A : Ed (Node b m d)), Initialized (graph b m d) H d ∧
      Path (graph b m d) H (point 0 0) (point (Fin.last b) (Fin.last m))
        (dist (graph b m d) (point 0 0) (point (Fin.last b) (Fin.last m)))
        b A (points b m d) ∧ #(A \ H) = b ∧
      let X := univ \ points b m d
      X.Nonempty ∧ X ⊆ around H (points b m d) ∧
      (∀ z ∈ X, #(nbr H z ∩ points b m d) = m+1) ∧
      (∑ z ∈ X, #(nbr H z ∩ points b m d)) = #X * (m+1) := by
  choose R sub small opt using fun x : Node b m d =>
    cheapest (fun y => (graph b m d).w s(x,y)) (nbr (graph b m d).E x) d
  have h : Picks (graph b m d) d R := fun u => ⟨sub u,small u,opt u⟩
  obtain ⟨A,Z,p,sz,all⟩ := blocks (F:=selected R) (fun k i => by
    rw [miss,ite_eq_left (chosen.mpr (.inl (retain_step h hd k i)))]) (fun k e => by
      have ne : k.castSucc ≠ k.succ := fun eq => by have := congrArg Fin.val eq; simp at this
      rcases chosen.mp e with e|e
      · exact no_cross h ne _ _ e
      exact no_cross h ne.symm _ _ e) (Fin.last b)
  have eq := Subset.antisymm sz (biUnion_subset.mpr (fun k _ => all k (Fin.le_last _)))
  subst Z
  have g := optimal p
  refine ⟨_,_,⟨R,h,rfl⟩,g,g.exactCost (tight_dist _ _ _),?_,?_,?_,?_⟩
  · exact ⟨hub 0 ⟨0,by omega⟩,mem_sdiff.mpr ⟨mem_univ _,hub_out _ _⟩⟩
  · exact fun z hz => (external h hd z (mem_sdiff.mp hz).2).1
  · exact fun z hz => (external h hd z (mem_sdiff.mp hz).2).2
  · exact (sum_congr rfl (fun z hz => (external h hd z (mem_sdiff.mp hz).2).2)).trans
      (by simp)

theorem loopfree (x : U) : s(x,x) ∉ (G).E := by
  have ne (u v : U) (h : Link u v) : u ≠ v := by
    cases h with
    | spoke => simp
    | step => intro h; have := congrArg Fin.val (point.inj h).2; simp at this
    | bridge => intro h; have := congrArg Fin.val (point.inj h).1; simp at this
  intro e
  exact (mem_undirected.mp e).elim (fun a => ne _ _ a rfl) (fun a => ne _ _ a rfl)

/-- A head's selected neighbor need not be selected by any forward tail.
This four-vertex case has exactly one missing edge. -/
theorem headGap :
    ∃ (S : Node 1 0 1 → Finset (Node 1 0 1)) (x y z : Node 1 0 1),
      Picks (graph 1 0 1) 1 S ∧ s(x,y) ∈ (graph 1 0 1).E ∧
      s(x,y) ∉ selected S ∧ (graph 1 0 1).w s(x,y) = dist (graph 1 0 1) x y ∧
      z ∈ S y ∧ z ∉ S x ∧ s(y,z) ∈ selected S := by
  choose S sub small opt using fun x : Node 1 0 1 =>
    cheapest (fun y => (graph 1 0 1).w s(x,y)) (nbr (graph 1 0 1).E x) 1
  have h : Picks (graph 1 0 1) 1 S := fun u => ⟨sub u,small u,opt u⟩
  let x : Node 1 0 1 := point 0 0
  let y : Node 1 0 1 := point 1 0
  have ne : (0 : Fin 2) ≠ 1 := by decide
  have e : s(x,y) ∈ (graph 1 0 1).E := bridge_edge 0
  have missxy : s(x,y) ∉ selected S := by
    rw [chosen]
    exact not_or.mpr ⟨no_cross h ne _ _,no_cross h ne.symm _ _⟩
  have eq : (graph 1 0 1).w s(x,y) = dist (graph 1 0 1) x y := by
    have le := potential label lip (exactRoute ⟨_,Can.edge e e⟩)
    apply le_antisymm _ (Can.edge e e).lower
    norm_num [x,y,graph,Sym2.lift_mk,len,label,base,ne] at le ⊢
    exact le
  have hz : hub 1 0 ∈ S y := by
    by_contra hn
    have size := ((h y).2.2 _ (mem_nbr.mpr (spoke_edge 1 0 0)) hn).1
    obtain ⟨z,mem⟩ := card_pos.mp (by omega : 0 < #(S y))
    have ez := mem_nbr.mp ((h y).1 mem)
    cases z with
    | point k i =>
      by_cases hk : (1:Fin 2) = k
      · subst k
        have hi : i = 0 := Fin.ext (by simp)
        subst i
        exact loopfree y ez
      exact no_cross h hk _ _ mem
    | hub k j =>
      rw [Sym2.eq_swap,← mem_nbr,hub_neighbors] at ez
      obtain ⟨_,_,he⟩ := mem_image.mp ez
      change point k _ = (point 1 0 : Node 1 0 1) at he
      have ek := (point.inj he).1
      subst k
      have ej : j = 0 := Fin.ext (by simp)
      exact hn (ej ▸ mem)
  refine ⟨S,x,y,hub 1 0,h,e,missxy,eq,hz,?_,chosen.mpr (.inl hz)⟩
  intro hz'
  have ex := mem_nbr.mp ((h x).1 hz')
  rw [Sym2.eq_swap,← mem_nbr,hub_neighbors] at ex
  simp [row,x] at ex

section Repair
variable {V : Type} [Fintype V] {g : Graph V} {S : V → Finset V}
  {x y : V} {a : ℝ} {i D : ℕ} {A : Ed V} {Z : Finset V}
  {u v : ℕ → V} {l : ℕ → ℝ}

def Counts (g : Graph V) (S : V → Finset V) (u v : ℕ → V)
    (i D : ℕ) (Z : Finset V) : Prop :=
    let P := (range i).filter (pre (weights g u v))
    let T := P.biUnion (fun j => S (u j))
    let B := (range i).biUnion (fun j => S (u j))
    i < 2*#P ∧ T ⊆ B ∧ B ⊆ around (selected S) Z ∧
    (∀ z, #(P.filter fun j => z ∈ S (u j)) ≤ 3) ∧
    (∑ j ∈ range i, #(S (u j))) = i*D ∧ i*D < 6*#T ∧ i*D < 6*#B

theorem count (pick : Picks g D S) (hd : 0 < D)
    (h : Chain g (selected S) x y a i Z u v l) (tight : Tight g x y a)
    (maj : i < 2*#((range i).filter (pre (weights g u v)))) :
    Counts g S u v i D Z := by
  let P := (range i).filter (pre (weights g u v))
  let T := P.biUnion (fun j => S (u j))
  let B := (range i).biUnion (fun j => S (u j))
  have sub : selected S ⊆ g.E := by
    intro e he
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact mem_nbr.mp ((pick _).1 hz)
  have localPick (j : ℕ) (hj : j ∈ range i) :
      #(S (u j)) = D ∧ ∀ z ∈ S (u j), Shares g (selected S) u v z j := by
    obtain ⟨_,_,e,ne⟩ := h.edges j (mem_range.mp hj)
    obtain ⟨sz,le⟩ := (pick _).2.2 _ (mem_nbr.mpr e) (fun hv => ne (chosen.mpr (.inl hv)))
    exact ⟨sz,fun z hz => ⟨chosen.mpr (.inl hz),le z hz⟩⟩
  have mult (z : V) : #(P.filter fun j => z ∈ S (u j)) ≤ 3 := by
    refine (card_le_card ?_).trans (lemma4 h tight sub z)
    intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    obtain ⟨jj,pr⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨jj,pr,(localPick _ jj).2 _ hz⟩
  have inc : T ⊆ B := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨j,(mem_filter.mp hj).1,hz⟩
  have low : #P*D ≤ 3*#T := by
    calc
      #P*D = ∑ _ ∈ P, D := by simp
      _ = ∑ j ∈ P, ∑ z ∈ T, if z ∈ S (u j) then (1:ℕ) else 0 := by
        refine sum_congr rfl fun j hj => ?_
        have eq : T.filter (fun z => z ∈ S (u j)) = S (u j) := by
          ext z
          exact mem_filter.trans (and_iff_right_of_imp fun hz => mem_biUnion.mpr ⟨j,hj,hz⟩)
        rw [← sum_filter,eq]
        simp [(localPick _ (mem_filter.mp hj).1).1]
      _ = ∑ z ∈ T, ∑ j ∈ P, if z ∈ S (u j) then (1:ℕ) else 0 := sum_comm
      _ ≤ ∑ _ ∈ T, 3 := by
        refine sum_le_sum fun z _ => ?_
        rw [← sum_filter]
        simpa using mult z
      _ = 3*#T := by simp [mul_comm]
  have strict : i*D < 6*#T := by
    have a' := Nat.mul_lt_mul_of_pos_right maj hd
    rw [mul_assoc] at a'
    change i*D < 2*(#P*D) at a'
    omega
  refine ⟨maj,inc,?_,mult,?_,strict,strict.trans_le (Nat.mul_le_mul_left 6 (card_le_card inc))⟩
  · intro z hz
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
    exact mem_around.mpr ⟨_,(h.edges _ (mem_range.mp hj)).1,chosen.mpr (.inl hz)⟩
  · exact (sum_congr rfl (fun j hj => (localPick _ hj).1)).trans (by simp)

/-- Use the pre-light tails in a favorable orientation. The mean over the
union of ALL chosen tails in that orientation is strictly below six. -/
theorem repair (pick : Picks g D S) (hd : 0 < D) (hi : 0 < i)
    (p : Path g (selected S) x y a i A Z) (tight : Tight g x y a) :
    ∃ f t c, Chain g (selected S) x y a i Z f t c ∧
      (Counts g S f t i D Z ∨ Counts g S (t ∘ flipAt i) (f ∘ flipAt i) i D Z) := by
  obtain ⟨f,t,c,h,back⟩ := twoWay p
  refine ⟨f,t,c,h,?_⟩
  rcases lemma3 (weights g f t) hi with m₁|m₂
  · exact .inl (count pick hd h tight m₁)
  exact .inr (count pick hd (h.backwards back) (fun _ e => tight _ e.rev)
    (m₂.trans_le (Nat.mul_le_mul_left _ (postFlip f t g i))))

theorem disjoint (pick : Picks g D S) (h : Chain g (selected S) x y a i Z u v l)
    (dis : Set.PairwiseDisjoint (↑(range i)) fun j => S (u j)) :
    #((range i).biUnion (fun j => S (u j))) = i*D := by
  rw [card_biUnion dis]
  suffices ∀ j ∈ range i, #(S (u j)) = D from (sum_congr rfl this).trans (by simp)
  intro j hj
  obtain ⟨_,_,e,ne⟩ := h.edges j (mem_range.mp hj)
  exact ((pick _).2.2 _ (mem_nbr.mpr e) (fun hv => ne (chosen.mpr (.inl hv)))).1

end Repair

section Near
variable {V : Type} {g : Graph V} {H A : Ed V} {x y v z : V}
  {a : ℝ} {i : ℕ} {Z : Finset V}

theorem nearRoute (sub : H ⊆ g.E) (h : near g H x v) (p : Can g g.E x v a) :
    Can g H x v (a + 2*g.W) := by
  obtain ⟨r,e,u⟩ := h
  have f := Can.edge (sub e) e
  have lb := (p.add (f.mono sub)).lower
  exact (u.add f.rev).weaken (by linarith [g.bound _ (sub e)])

theorem nearOnPath (sub : H ⊆ g.E) (p : Path g H x y a i A Z) (hv : v ∈ Z)
    (left : near g H x v) (right : near g H y v) : Can g H x y (a+4*g.W) := by
  obtain ⟨_,_,_,_,_,_,_,_,f,t,eq,_⟩ := p.cut hv
  exact ((nearRoute sub left (f.use f.sub)).add
    (nearRoute sub right (t.rev.use t.sub)).rev).weaken (by linarith)

theorem afterBuy (p : Path g H x y a i A Z) (t : Tight g x y a)
    (hv : v ∈ Z) (e : s(v,z) ∈ H) : near g (H ∪ A) x z ∧ near g (H ∪ A) y z := by
  obtain ⟨b,c,_,_,_,_,_,_,f,q,eq,_,ha,_⟩ := p.cut hv
  have ex : s(z,v) ∈ H ∪ A := by rw [Sym2.eq_swap]; exact mem_union_left _ e
  have lf := t _ ((exactRoute ⟨_,f.use f.sub⟩).add (q.use q.sub))
  have rt := t _ ((f.use f.sub).add (exactRoute ⟨_,q.rev.use q.sub⟩).rev)
  refine ⟨⟨v,ex,?_⟩,⟨v,ex,?_⟩⟩
  · exact (f.use (by rw [ha]; exact subset_union_left.trans subset_union_right)).weaken
      (by linarith)
  · exact (q.rev.use (by rw [ha]; exact subset_union_right.trans subset_union_right)).weaken
      (by linarith)
end Near
end WA.Neighborhood
