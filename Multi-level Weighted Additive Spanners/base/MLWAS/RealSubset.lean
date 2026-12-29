import MLWAS.Vicinity
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {p : Param V}

theorem via_hub (sub : H ⊆ G.E) (hx : D.x ∈ active G S) (hy : D.y ∈ active G S)
    (u : a < levels G) (large : p.B*scale a ≤ (region H D (scale a)).card) :
    Within G (finish G H S p) D.x D.y (limit D) := by
  have m : region H D (scale a) ∈ tasks G H p.B (scale a) := by
    obtain ⟨e,he,eq⟩ := mem_image.mp (Cube.trip_mem D)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,he,by rw [eq]⟩,large⟩
  obtain ⟨z,hz,hc⟩ := (choose_hubs G H p.pos p.sq (scale a)
    (by unfold scale; positivity)).choose_spec.2 _ m
  obtain ⟨t,live,cheap⟩ := (mem_filter.mp hc).2
  have h : H ⊆ finish G H S p := subset_union_left
  have inc : attachAll G H (active G S) (hubsAt G H p a) (scale a) ⊆ finish G H S p :=
    fun _ he => mem_union_right _ (mem_biUnion.mpr ⟨_,mem_range.mpr u,he⟩)
  unfold total left right at cheap
  obtain ⟨_,c,r⟩ := route sub h inc hx hz live.left (by omega)
  obtain ⟨_,d,q⟩ := route sub h inc hy hz live.right (by omega)
  exact ⟨_,by linarith,r.append q.rev⟩

theorem cover (sub : H ⊆ G.E) (li : Light G H (5*p.B))
    (hx : D.x ∈ active G S) (hy : D.y ∈ active G S) :
    Within G (finish G H S p) D.x D.y (limit D) := by
  obtain ⟨r,l,q⟩ := counted_trip D H
  by_cases hr : r = 0
  · subst r
    exact ⟨_,le_add_of_nonneg_right (by have := G.pos; positivity : 0 ≤ 2*G.W),
      q.free.mono subset_union_left⟩
  let a := Nat.log 2 r
  have u : a < levels G := Nat.lt_succ_of_le (Nat.log_mono_right (show r ≤ 2*G.E.card+1 by omega))
  have lo : scale a ≤ r := Nat.pow_log_le_self _ hr
  have hi : r < 2*scale a := by
    simpa [scale,a,pow_succ'] using Nat.lt_pow_succ_log_self (show 1 < 2 by decide) r
  exact via_hub sub hx hy u (packing sub li q lo hi)

theorem valid (sub : H ⊆ G.E) (li : Light G H (5*p.B)) (S : Finset V) :
    Spans G (finish G H S p) (2*G.W) S := by
  refine ⟨finish_sub sub,?_⟩
  intro x hx y hy t w
  by_cases e : x = y
  · subst y
    exact ⟨_,.nil _,by linarith [nonneg Subset.rfl w,G.pos]⟩
  obtain ⟨d,r,l⟩ := shortest Subset.rfl (show ∃ i, Walk G G.E x y i from ⟨_,w⟩)
  let D : Trip G := ⟨x,y,d,r,l⟩
  have a : x ∈ active G S := mem_filter.mpr ⟨hx,y,hy,Ne.symm e,_,w⟩
  have b : y ∈ active G S := mem_filter.mpr ⟨hy,x,hx,e,_,w.rev⟩
  obtain ⟨_,le,h⟩ := cover (D:=D) sub li a b
  exact ⟨_,h,le.trans (add_le_add (l _ w) le_rfl)⟩

def tune (V : Type) [Fintype V] (a : ℕ) : Param V :=
  let b := Nat.sqrt a + 1
  ⟨b,Nat.succ_pos _,Fintype.card V / b + 1, (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le⟩

def solve (G : Graph V) (S : Finset V) :=
  if active G S = ∅ then ∅ else
    let p := tune V (active G S).card
    finish G (seed G (5*p.B)) S p

def factor (G : Graph V) := 5 + 8*levels G*hubBits V

theorem estimate (h : a ≤ Fintype.card V) :
    (tune V a).U*a ≤ 2*Fintype.card V*(tune V a).B := by
  let b := Nat.sqrt a + 1
  let n := Fintype.card V
  have bound : a ≤ b*b := (Nat.lt_succ_sqrt _).le
  have big : a ≤ n*b := h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have m := (Nat.mul_le_mul_left (n/b) bound).trans
    ((Nat.mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right b (Nat.div_mul_le_self _ _)))
  change (n/b+1)*a ≤ 2*n*b
  rw [Nat.add_mul,one_mul, Nat.mul_assoc 2]
  omega

theorem solver (G : Graph V) (S : Finset V) :
    Spans G (solve G S) (2*G.W) S ∧
    ((solve G S).card:ℝ) ≤ 2*factor G*Fintype.card V*Real.sqrt (active G S).card := by
  unfold solve
  split
  next h => exact ⟨trivial_level h,by simp [h]⟩
  next h =>
    let m := (active G S).card
    let p := tune V m
    refine ⟨valid (p:=p) (seed_sub G (5*p.B)) (seed_light G (5*p.B)) S,?_⟩
    have eq : p.B = Nat.sqrt m+1 := rfl
    have pos : 0 < m := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have a : (p.B:ℝ) ≤ 2*Real.sqrt m := by
      have v : (Nat.sqrt m:ℝ) ≤ Real.sqrt m := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        rw [sq]; exact_mod_cast Nat.sqrt_le m
      have b := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ m by exact_mod_cast pos)
      rw [eq,Nat.cast_add,Nat.cast_one]; linarith
    have size : (finish G (seed G (5*p.B)) S p).card ≤ factor G*Fintype.card V*p.B := by
      apply (finish_size ..).trans
      apply (Nat.add_le_add (seed_card ..) le_rfl).trans
      have u : p.U*m ≤ 2*Fintype.card V*p.B := estimate (card_le_univ _)
      unfold factor
      convert Nat.add_le_add_left (Nat.mul_le_mul_left (levels G*4*hubBits V) u)
        (Fintype.card V*(5*p.B)) using 1 <;> (try unfold m) <;> ring
    apply (Nat.cast_le (α:=ℝ) |>.mpr size).trans
    push_cast
    convert mul_le_mul_of_nonneg_left a
      (show (0:ℝ) ≤ factor G*Fintype.card V by positivity) using 1
    unfold m
    ring

end
end MLWAS.Continuous.Pack

