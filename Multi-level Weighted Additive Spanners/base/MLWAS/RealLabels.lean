import MLWAS.Calendar
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

def levels (G : Graph V) := Nat.log 2 (2*G.E.card+1)+1
def scale (i : ℕ) := 2^i

variable [Fintype V]

abbrev Label (G : Graph V) :=
  V × V × Fin (width G) × Fin (G.E.card+1) × Fin (G.E.card+1)

def clock (G : Graph V) (r : Label G) := slot G r.1 r.2.1 r.2.2.1
def score (G : Graph V) (r : Label G) := frac r.2.2.2.1.val r.2.2.2.2.val
def cut (G : Graph V) (R : Finset (Label G)) :=
  G.E.filter fun e => ∃ u ∈ R, ∃ v ∈ R, e = s(u.2.1,v.2.1) ∧
    clock G u + G.w e = clock G v ∧ score G u < score G v

def label (H : Edges V) (D : Trip G) (v : V) (r : Fin (width G)) : Label G :=
  let i := slot G D.x v r
  (D.x,v,r,⟨left H D v i,Nat.lt_succ_of_le need_le⟩,
    ⟨right H D v i,Nat.lt_succ_of_le need_le⟩)

def Cheap (H : Edges V) (D : Trip G) (k : ℕ) (v : V) (i : ℝ) :=
  Live D v i ∧ total H D v i < 2*k

def region (H : Edges V) (D : Trip G) (k : ℕ) :=
  univ.filter fun v => ∃ i, Cheap H D k v i

def labels (H : Edges V) (D : Trip G) (k : ℕ) :=
  ((region H D k ×ˢ (univ : Finset (Fin (width G)))).image
    fun p => label H D p.1 p.2).filter fun r => Cheap H D k r.2.1 (clock G r)

theorem label_size (H : Edges V) (D : Trip G) (k : ℕ) :
    (labels H D k).card ≤ (region H D k).card * width G := by
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  simp

theorem encode (w : Walk G G.E D.x x i) (h : Cheap H D k x i) :
    ∃ r ∈ labels H D k, r.2.1 = x ∧ clock G r = i ∧ score G r = potential H D x i := by
  obtain ⟨a,b⟩ := h.1.window.1
  obtain ⟨j,t⟩ := slot_spec (dates_iff.mpr ⟨w,b⟩)
  have r : x ∈ region H D k := mem_filter.mpr ⟨mem_univ _,_,h⟩
  refine ⟨label H D x j,mem_filter.mpr ⟨mem_image.mpr ⟨(x,j),mem_product.mpr
    ⟨r,mem_univ _⟩,rfl⟩,?_⟩,rfl,t,?_⟩
  · change Cheap H D k x (slot G D.x x j)
    rwa [t]
  · change potential H D x (slot G D.x x j) = _
    rw [t]

theorem decode {r : Label G} (h : r ∈ labels H D k) :
    Live D r.2.1 (clock G r) ∧ score G r = potential H D r.2.1 (clock G r) := by
  obtain ⟨u,v⟩ := mem_filter.mp h
  obtain ⟨p,_,rfl⟩ := mem_image.mp u
  exact ⟨v.1,rfl⟩

omit [Fintype V] in
theorem one_step (m : Miss H D) (u : Live D x i) (v : Live D y j)
    (e : s(x,y) ∈ G.E) (dt : i+G.w s(x,y) = j)
    (h : potential H D x i < potential H D y j) :
    s(x,y) ∉ H ∧ (↑(max (total H D x i) (total H D y j)):ℝ) *
      (potential H D y j - potential H D x i) ≤ 1 := by
  have f := step_need (H := H) u.left e dt.le
  have g := step_need (H := H) (j := limit D-i) v.right
    (show s(y,x) ∈ G.E by rwa [Sym2.eq_swap]) (by
      rw [Sym2.eq_swap]; have := v.time; linarith)
  rw [Sym2.eq_swap (a := y) (b := x)] at g
  constructor
  · intro he
    have le := gradient (positive m u) (positive m v)
      (u := 0) (f.2 he) (g.2 he)
      (show 1 ≤ max (total H D x i) (total H D y j) from
        (positive m u).trans_le (le_max_left ..))
    simp only [Nat.cast_one,one_mul,Nat.cast_zero] at le
    exact (sub_pos.mpr h).not_ge le
  · simpa only [Nat.cast_one,total,potential] using
      gradient (positive m u) (positive m v) f.1 g.1 le_rfl

theorem missed (m : Miss H D) (k : ℕ) :
    Disjoint (cut G (labels H D k)) H := by
  apply disjoint_left.mpr
  intro e h he
  obtain ⟨eG,u,hu,v,hv,rfl,dt,hp⟩ := mem_filter.mp h
  obtain ⟨lu,eu⟩ := decode hu
  obtain ⟨lv,ev⟩ := decode hv
  rw [eu,ev] at hp
  exact (one_step m lu lv eG dt hp).1 he

def band (H : Edges V) (D : Trip G) (j : ℕ) (e : Sym2 V) : ℝ :=
  if e ∈ cut G (labels H D (scale j)) then 1 / (scale j:ℝ) else 0

def toll (H : Edges V) (D : Trip G) (e : Sym2 V) :=
  ∑ j ∈ range (levels G), band H D j e

theorem band_pos (H : Edges V) (D : Trip G) (j : ℕ) (e : Sym2 V) :
    0 ≤ band H D j e := by
  unfold band; split <;> positivity

theorem toll_pos (H : Edges V) (D : Trip G) (e : Sym2 V) :
    0 ≤ toll H D e := sum_nonneg fun j _ => band_pos H D j e

theorem rise (pre : Walk G G.E D.x x i) (m : Miss H D) (u : Live D x i) (v : Live D y j)
    (e : s(x,y) ∈ G.E) (dt : i+G.w s(x,y) = j) :
    potential H D y j - potential H D x i ≤ toll H D s(x,y) := by
  by_cases h : potential H D x i < potential H D y j
  · let a := max (total H D x i) (total H D y j)
    let l := Nat.log 2 a
    have pos : 0 < a := (positive m u).trans_le (le_max_left ..)
    have le : a ≤ 2 * G.E.card + 1 := by
      have e₁ : left H D x i ≤ G.E.card := need_le
      have e₂ : left H D y j ≤ G.E.card := need_le
      have e₃ : right H D x i ≤ G.E.card := need_le
      have e₄ : right H D y j ≤ G.E.card := need_le
      unfold a total; omega
    have r : l ∈ range (levels G) := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right le))
    have lk : scale l ≤ a := Nat.pow_log_le_self 2 pos.ne'
    have uk : a < 2 * scale l := by
      simpa [scale,l,pow_succ',a] using Nat.lt_pow_succ_log_self (show 1 < 2 by decide) a
    obtain ⟨x',hx,ex,tx,sx⟩ := encode pre (H := H) (k := scale l)
      (show Cheap H D (scale l) x i from ⟨u,lt_of_le_of_lt (le_max_left ..) uk⟩)
    obtain ⟨y',hy,ey,ty,sy⟩ := encode (show Walk G G.E D.x y j by rw [← dt]; exact pre.append (.edge e))
      (show Cheap H D (scale l) y j from ⟨v,lt_of_le_of_lt (le_max_right ..) uk⟩)
    have entry : s(x,y) ∈ cut G (labels H D (scale l)) := by
      exact mem_filter.mpr ⟨e,x',hx,y',hy,by rw [ex,ey],by rw [tx,ty,dt],by rwa [sx,sy]⟩
    apply le_trans _ (single_le_sum (f := fun j => band H D j s(x,y))
      (fun j _ => band_pos H D j _) r)
    rw [band,ite_eq_left entry,le_div_iff₀ (by unfold scale; positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lk) (sub_pos.mpr h).le).trans
      (one_step m u v e dt h).2
  exact (sub_nonpos.mpr (not_lt.mp h)).trans (toll_pos ..)

end
end MLWAS.Continuous

