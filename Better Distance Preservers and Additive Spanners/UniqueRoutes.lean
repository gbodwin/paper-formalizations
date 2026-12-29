import Perturbation
namespace Better.Ties
open Finset Balls
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V} {n m B : ℕ}

noncomputable def cost (B : ℕ) (w : Walk (arcs G) x y n) := n*B + toll w

theorem edge_cost (B : ℕ) (w : Walk (arcs G) x y n) :
    cost B w = ∑ i ∈ range n, (B+(mark (w.atV i)+mark (w.atV (i+1)))) := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rfl

def Best (B : ℕ) (w : Walk (arcs G) x y n) :=
  ∀ ⦃m : ℕ⦄ (v : Walk (arcs G) x y m), cost B w ≤ cost B v

theorem bounded_toll (w : Walk (arcs G) x y n) (h : Short (arcs G) x y n) :
    toll w < 2*2^Fintype.card V := by
  have sub : code w ⊆ range (Fintype.card V) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Fintype.equivFin V (w.atV i)).isLt
  have bd := sum_le_sum_of_subset_of_nonneg (f := fun i => (2:ℕ)^i) sub (fun _ _ _ => Nat.zero_le _)
  rw [code_sum w h,Nat.geomSum_eq (by decide : 2 ≤ 2)] at bd
  simp only [Nat.reduceSub,Nat.div_one] at bd
  have : 0 < 2^Fintype.card V := by positivity
  have := mark_total w
  omega

theorem choose_best (big : 2*2^Fintype.card V ≤ B) (r : G.Reachable x y) :
    ∃ n, ∃ w : Walk (arcs G) x y n, Short (arcs G) x y n ∧ Best B w := by
  classical
  obtain ⟨p,eq⟩ := r.exists_walk_length_eq_edist
  have short : Short (arcs G) x y p.length := by
    intro k v
    exact ENat.natCast_le_natCast.mp (eq.le.trans (walk_bound (fun _ _ h => mem_arcs.mp h) v))
  obtain ⟨w⟩ := walk_of_edist eq.symm
  have ex : ∃ t, ∃ v : Walk (arcs G) x y p.length, toll v = t := ⟨_,w,rfl⟩
  obtain ⟨u,hu⟩ := Nat.find_spec ex
  refine ⟨_,u,short,?_⟩
  intro m v
  rcases (short v).eq_or_lt with h|h
  · subst m
    exact Nat.add_le_add_left (hu.le.trans (Nat.find_min' ex ⟨v,rfl⟩)) _
  have step := Nat.mul_le_mul_right B h
  rw [Nat.succ_mul] at step
  have small := (bounded_toll u short).trans_le big
  unfold cost
  omega

theorem Best.short {w : Walk (arcs G) x y n} (best : Best B w)
    (big : 2*2^Fintype.card V ≤ B) : Short (arcs G) x y n := by
  have r := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n)
      (walk_bound (H := G) (fun _ _ h => mem_arcs.mp h) w))
  obtain ⟨l,v,sh,_⟩ := choose_best big r
  have less := (bounded_toll v sh).trans_le big
  have comp := best v
  unfold cost at comp
  have h : n ≤ l := by
    by_contra! lt
    have step := Nat.mul_le_mul_right B lt
    rw [Nat.succ_mul] at step
    omega
  exact fun _ q => h.trans (sh q)

theorem Best.unique {w : Walk (arcs G) x y n} {v : Walk (arcs G) x y m}
    (h : Best B w) (k : Best B v) (big : 2*2^Fintype.card V ≤ B) :
    n = m ∧ ∀ i ≤ n, w.atV i = v.atV i := by
  have p := h.short big
  have q := k.short big
  have eq := le_antisymm (p v) (q w)
  subst m
  have same := le_antisymm (h v) (k w)
  unfold cost at same
  have s : ∑ i ∈ code w, (2:ℕ)^i = ∑ i ∈ code v, (2:ℕ)^i := by
    rw [code_sum w p,code_sum v q]
    have a := mark_total w
    have b := mark_total v
    omega
  refine ⟨rfl,?_⟩
  intro i hi
  have incl := binary_sub s (show label (w.atV i) ∈ code w from
    mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  obtain ⟨j,hj,a⟩ := mem_image.mp incl
  have e : v.atV j = w.atV i := label_inj a
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  have t := v.prefixShort (Subset.refl _) q le
  rw [e] at t
  have u := w.prefixShort (Subset.refl _) p hi
  rw [← e] at u
  have eq := le_antisymm (t (w.pre i hi)) (u (v.pre j le))
  exact e.symm.trans (congrArg v.atV eq)

theorem Best.rev {w : Walk (arcs G) x y n} (h : Best B w) (sy : Symm (arcs G)) :
    Best B (w.rev sy) := by
  intro k v
  have e := h (v.rev sy)
  unfold cost at e ⊢
  rwa [toll_rev] at e ⊢

theorem toll_split (w : Walk (arcs G) x y n) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    toll w = toll (w.pre i (ij.trans jn)) + toll (w.portion i j ij jn) + toll (w.post j jn) := by
  let f := fun k => mark (w.atV k)+mark (w.atV (k+1))
  have a := sum_range_add f i (j-i)
  have b := sum_range_add f j (n-j)
  rw [Nat.add_sub_of_le ij] at a
  rw [Nat.add_sub_of_le jn] at b
  change (∑ k ∈ range n, f k) = _
  rw [b,a]
  simp only [toll,f,Walk.pre,Walk.portion,Walk.post,Nat.add_assoc]

theorem Best.part {w : Walk (arcs G) x y n} (h : Best B w)
    {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : Best B (w.portion i j ij jn) := by
  intro k v
  have e := h (((w.pre i (ij.trans jn)).join v).join (w.post j jn))
  unfold cost at e ⊢
  rw [toll_join,toll_join,toll_split w ij jn,
    show n*B = i*B + (j-i)*B + (n-j)*B by rw [← add_mul,← add_mul];congr 1;omega,
    add_mul,add_mul] at e
  omega
end Better.Ties
