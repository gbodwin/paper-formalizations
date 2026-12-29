import ReachabilityPreservers.Parabola

namespace ReachabilityPreservers.Parabola
open Finset
variable {A : Finset Point} {W M l q : ℕ} {H : Graph Point}

theorem mod_tight {x b m : ℕ} (h : b % m = x % m) (lo : b ≤ x) (hi : x < b+m) : x = b := by
  have a := Nat.mod_add_div b m
  have c := Nat.mod_add_div x m
  rcases lt_or_ge (b/m) (x/m) with t|t
  · have z := Nat.mul_le_mul_left m t
    rw [Nat.mul_succ] at z
    omega
  · have z := Nat.mul_le_mul_left m t
    omega

theorem forced {a : Point} (ha : a ∈ A)
    (data : ∀ u ∈ A, u.1 < q ∧ u.2.1 + l*u.1 ≤ W)
    (large : l*q^2 < M)
    (p : Preserves (grid A W M l) H (demands A W M l)) :
    ∀ j < l, arc a j ∈ H := by
  have r := p.2 (src W M a,line a l) (mem_image.mpr ⟨a,ha,rfl⟩) (line_reach ha W M l)
  obtain ⟨hi,hw⟩ := data a ha
  rcases trace hi data p.1 r with h|⟨j,x,y,b,hz,hb,h1,h2,h3⟩
  · simp [line,src,pt] at h
  simp only [line,pt,Prod.mk.injEq,Nat.succ.injEq] at hz
  obtain ⟨rfl,rfl,rfl⟩ := hz
  have eq : cost W a.1 l (a.2.1+l*a.1) (a.2.2+l*a.1^2) = cost W a.1 0 a.2.1 a.2.2 := by
    unfold cost
    have e : W-a.2.1 = W-(a.2.1+l*a.1)+l*a.1 := by omega
    rw [e]
    ring
  apply h3 _ rfl rfl
  exact mod_tight (by rw [eq]; exact hb) h1 (by omega)

theorem arc_unique (a b : Point) (i j : ℕ) (eq : arc a i = arc b j) :
    a = b ∧ i = j := by
  simp only [arc,line,pt,Prod.mk.injEq,Nat.succ.injEq,add_mul,one_mul] at eq
  obtain ⟨⟨rfl,ax,ay⟩,_,bx,_⟩ := eq
  have h : a.1 = b.1 := by omega
  rw [h] at ax ay
  exact ⟨Prod.ext h (Prod.ext (by omega) (by omega)),rfl⟩

theorem grid_lower (data : ∀ u ∈ A, u.1 < q ∧ u.2.1 + l*u.1 ≤ W)
    (large : l*q^2 < M) (p : Preserves (grid A W M l) H (demands A W M l)) :
    A.card * l ≤ H.card := by
  rw [← card_range l,← card_product]
  refine card_le_card_of_injOn (fun z => arc z.1 z.2) ?_ ?_
  · intro z hz
    obtain ⟨a,b⟩ := mem_product.mp hz
    exact forced a data large p _ (mem_range.mp b)
  · intro x _ y _ eq
    obtain ⟨a,b⟩ := arc_unique _ _ _ _ eq
    exact Prod.ext a b

def inside (U : Finset Point) (G : Graph Point) := G ⊆ U ×ˢ U

/-- Exact finite lower-bound specification. Vertices outside U are absent, and isolated
vertices of U are allowed. -/
def Lower (n p s m : ℕ) :=
  ∃ (U S : Finset Point) (G P : Graph Point),
    U.card = n ∧ S ⊆ U ∧ S.card = s ∧ inside U G ∧ P ⊆ S ×ˢ U ∧ P.card = p ∧
    ∀ H, Preserves G H P → m ≤ H.card

theorem pad {U S : Finset Point} {G P : Graph Point} {n p s m : ℕ}
    (un : U.card ≤ n) (su : S ⊆ U) (ss : S.card ≤ s) (sn : s ≤ n)
    (g : inside U G) (pair : P ⊆ S ×ˢ U) (pp : P.card ≤ p) (cap : p ≤ s*n)
    (lb : ∀ H, Preserves G H P → m ≤ H.card) : Lower n p s m := by
  let A := (range n).image (fun i => (i,0,0) : ℕ → Point)
  have na : n ≤ (U ∪ A).card := by
    have h : A.card = n := by
      rw [show A = _ from rfl,card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).1),card_range]
    exact h.ge.trans (card_le_card subset_union_right)
  obtain ⟨V,uv,_,vn⟩ := exists_subsuperset_card_eq subset_union_left un na
  obtain ⟨T,st,tv,ts⟩ := exists_subsuperset_card_eq (su.trans uv) ss (sn.trans vn.ge)
  have sub : P ⊆ T ×ˢ V := pair.trans (product_subset_product st uv)
  obtain ⟨Q,pq,qt,qp⟩ := exists_subsuperset_card_eq sub pp (by rw [card_product,ts,vn]; exact cap)
  exact ⟨V,T,G,Q,vn,tv,ts,Subset.trans g (product_subset_product uv uv),qt,qp,
    fun H h => lb H ⟨h.1,fun z hz => h.2 z (pq hz)⟩⟩

theorem family_size (a b c : ℕ) : (family a b c).card = a * (b*c) := by
  simp [family]

theorem family_mem {a b c : ℕ} {v : Point} :
    v ∈ family a b c ↔ v.1 < a ∧ v.2.1 < b ∧ v.2.2 < c := by simp [family]

theorem construction {n p s q w h l : ℕ} (hl : 0 < l) (hh : 0 < h)
    (hw : l*q ≤ w) (height : l*q^2 ≤ h)
    (budget : q*(2*h) + (l+1)*(2*w*(2*h)) ≤ n) (sources : q*(2*h) ≤ s)
    (pairs : q*(w*h) ≤ p) (sn : s ≤ n) (cap : p ≤ s*n) :
    Lower n p s (q*(w*h)*l) := by
  let A := family q w h
  let W := 2*w
  let M := 2*h
  let S := family 1 q M
  let B := (family (l+1) W M).image (fun z => pt z.1 z.2.1 z.2.2)
  let U := S ∪ B
  have size : A.card = q*(w*h) := family_size _ _ _
  have sc : S.card = q*(2*h) := by simp only [S,M,family_size,one_mul]
  have un : U.card ≤ n := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add le_rfl card_image_le).trans
    rw [sc,family_size]
    exact budget
  have root (a) (ha : a ∈ A) : src W M a ∈ S := by
    exact family_mem.mpr ⟨Nat.zero_lt_succ _,(family_mem.mp ha).1,Nat.mod_lt _ (by unfold M; omega)⟩
  have bounds (a) (ha : a ∈ A) (j : ℕ) (hj : j ≤ l) :
      a.2.1+j*a.1 < W ∧ a.2.2+j*a.1^2 < M := by
    obtain ⟨i,x,y⟩ := family_mem.mp ha
    have u := (Nat.mul_le_mul hj i.le).trans hw
    have v := (Nat.mul_le_mul hj (Nat.pow_le_pow_left i.le 2)).trans height
    unfold W M
    omega
  have lineU (a) (ha : a ∈ A) (j) (hj : j ≤ l) : line a j ∈ U := by
    apply mem_union_right
    exact mem_image.mpr ⟨(j,a.2.1+j*a.1,a.2.2+j*a.1^2),
      family_mem.mpr ⟨Nat.lt_succ_of_le hj,bounds a ha j hj⟩,rfl⟩
  apply pad (G := grid A W M l) (P := demands A W M l) (S := S) un subset_union_left
    (sc.le.trans sources) sn _ _ (card_image_le.trans (size.le.trans pairs)) cap
  · intro H pH
    rw [← size]
    exact grid_lower (q := q) (fun u hu => ⟨(family_mem.mp hu).1,(bounds u hu l le_rfl).1.le⟩)
      (by unfold M; omega) pH
  · intro e he
    rcases mem_union.mp he with u|u
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp u
      exact mem_product.mpr ⟨mem_union_left _ (root _ ha),lineU a ha 0 hl.le⟩
    · obtain ⟨⟨a,j⟩,ha,rfl⟩ := mem_image.mp u
      obtain ⟨h1,h2⟩ := mem_product.mp ha
      have up : j+1 ≤ l := mem_range.mp h2
      exact mem_product.mpr ⟨lineU a h1 j (by omega),lineU a h1 _ up⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨root a ha,lineU _ ha _ le_rfl⟩

end ReachabilityPreservers.Parabola
