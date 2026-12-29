import OptimalInner.Charge
import OptimalInner.Transfer

namespace OptimalInner.Move
noncomputable section

def entries (f : ℕ → Entry) : ℕ → List Entry
  | 0 => []
  | n+1 => f 0 :: entries (fun i => f (i+1)) n

theorem entries_total (n : ℕ) (f : ℕ → Entry) :
    total (entries f n) = ∑ i ∈ Finset.range n, (f i).cost := by
  induction n generalizing f with
  | zero => simp [entries,total]
  | succ n ih => rw [entries,total,ih,Finset.sum_range_succ',add_comm]

theorem counted (n : ℕ) (f : ℕ → Entry)
    (h : ∃ i < n, (f i).kind = .costly) :
    0 < count (entries f n) := by
  induction n generalizing f with
  | zero => obtain ⟨i,hi,-⟩ := h; omega
  | succ n ih =>
    rw [entries,count]
    split
    · omega
    · rename_i hn
      obtain ⟨i,hi,e⟩ := h
      cases i with
      | zero => contradiction
      | succ i => exact ih _ ⟨i,by omega,e⟩

theorem entries_valid (n : ℕ) (f : ℕ → Entry) {H L : ℝ}
    (one : ∀ i < n, ((f i).kind = .costly → H ≤ (f i).cost) ∧ -L ≤ (f i).cost)
    (two : ∀ i, i+1 < n → ((f (i+1)).kind = .wrong → (f i).kind = .costly) ∧
      ((f i).kind = .sameStripe → (f (i+1)).kind = .sameStripe →
        0 ≤ (f i).cost + (f (i+1)).cost)) :
    valid H L (entries f n) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    rw [entries,valid]
    have h := one 0 (by omega)
    refine ⟨h.1,h.2,?_,ih _ (fun i hi => one _ (by omega : i+1 < n+1))
      (fun i hi => two (i+1) (by omega))⟩
    intro e t eq
    cases n with
    | zero => cases eq
    | succ n =>
      rw [entries] at eq
      obtain ⟨rfl,-⟩ := List.cons.inj eq
      exact two 0 (by omega)

theorem no_costly (n : ℕ) (f : ℕ → Entry) {H L : ℝ} (hL : 0 ≤ L)
    (large : 8*L ≤ H) (good : valid H L (entries f n))
    (cheap : 2*(∑ i ∈ Finset.range n, (f i).cost) < H) (i : ℕ) (hi : i < n) :
    (f i).kind ≠ .costly := by
  intro bad
  have ht := charge_bound hL large _ good (counted n f ⟨i,hi,bad⟩)
  rw [entries_total] at ht
  exact cheap.not_ge ht

end
end OptimalInner.Move

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe Move
noncomputable section

variable {m ν f d ψ k b l n : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν} {g : Good m ν f d ψ a r c h}

def ready (d : ℕ) (p : Label) (v : Base m ν) :=
  ∃ j, v.2 = Attach.port d false ((A.port p.2.1).1,j)

theorem port_of_coord (hd : p ∈ family a r (labels c h)) (z : Bool) :
    (A.port (coord p.2.1 p.2.2 z)).1 = (A.port p.2.1).1 := by
  cases z
  · rfl
  · exact (A.matching _ (family_iff.mp hd).1.2).symm

theorem first_ready (hd : p ∈ family a r (labels c h)) (t : SectionsOf A g s p k b l n) :
    ready A d p (t.enter 0) := by
  rw [t.first]
  refine ⟨(A.port (before p 1)).2,?_⟩
  change Attach.port d false (A.port (before p 1)) = _
  rw [← port_of_coord A hd (!(atV p 1).side)]
  rfl

theorem far_letter (hc : 0 < c) (hh : 0 < h) (rad : r = radius c h) {x w : ℤ}
    (hx : x ∈ letters c h) (hw : w ∈ letters c h)
    (ne : (A.port w).1 ≠ (A.port x).1) :
    7*(r : ℝ) ≤ 16*c*((w : ℝ)-x) ∨ 7*(r : ℝ) ≤ 16*c*((x : ℝ)-w) := by
  obtain ⟨⟨i,j⟩,mx,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨u,v⟩,mw,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp mx
  obtain ⟨-,hv⟩ := Finset.mem_product.mp mw
  have sep {i j u v : ℤ} (j' : j ∈ cols h) (v' : v ∈ cols h) (lt : i < u) :
      7*r ≤ 16*c*(entry c h u v - entry c h i j) := by
    rw [rad,radius]
    linarith only [mul_le_mul_of_nonneg_left (separation hc hh j' v' lt) hc.le]
  change (A.port (entry c h u v)).1 ≠ (A.port (entry c h i j)).1 at ne
  rcases lt_trichotomy i u with lt|eq|gt
  · left; exact_mod_cast sep hj hv lt
  · subst u
    exact (ne (A.matching _ (Finset.mem_image.mpr
      ⟨(i,v,j),Finset.mem_product.mpr ⟨hi,Finset.mem_product.mpr ⟨hv,hj⟩⟩,rfl⟩))).elim
  · right; exact_mod_cast sep hv hj gt

theorem parameters (g : Good m ν f d ψ a r c h)
    (hc : 128 ≤ c) (hd : p ∈ family a r (labels c h))
    (small : 8*c^3*(Attach.length m ν f d : ℤ) ≤ ψ) :
    Params r c p.2.1 p.2.2 ψ (Attach.length m ν f d) := by
  have hz := (family_iff.mp hd).1.2
  obtain ⟨⟨x₁,x₂⟩,y₁,y₂⟩ := g.dirs _ hz
  have diff : p.2.1-p.2.2 ≤ h ∧ p.2.2-p.2.1 ≤ h := by
    obtain ⟨⟨i,j,u⟩,mem,eq⟩ := Finset.mem_image.mp hz
    obtain ⟨hj,hu⟩ := Finset.mem_product.mp (Finset.mem_product.mp mem).2
    rw [← eq]
    simp only [entry]
    change j ∈ cols h at hj
    change u ∈ cols h at hu
    have := col_mem.mp hj
    have := col_mem.mp hu
    omega
  have bound {z : ℤ} (hz : z ≤ h) : 16*c^3*z ≤ r := by
    rw [g.rad,radius]
    exact mul_le_mul_of_nonneg_left hz (mul_nonneg (by decide) (pow_nonneg g.cp.le _))
  refine ⟨by exact_mod_cast g.rp,by exact_mod_cast (show (4 : ℤ) ≤ c by omega),
    (div_le_iff₀ (by norm_num)).mpr ?_,by exact_mod_cast x₂,
    (div_le_iff₀ (by norm_num)).mpr ?_,by exact_mod_cast y₂,
    by exact_mod_cast bound diff.1,by exact_mod_cast bound diff.2,
    by exact_mod_cast g.pipe,Nat.cast_nonneg _,by exact_mod_cast small⟩
  · rw [mul_comm]; exact_mod_cast x₁
  · rw [mul_comm]; exact_mod_cast y₁

def axis (p : Label) (v : Vertex) := coord p.2.1 p.2.2 v.side
def value (p : Label) (v : Vertex) : ℝ := score p.2.1 p.2.2 v

theorem value_step (p : Label) (v : Vertex) (w : ℤ) :
    value p (advance v w)-value p v = gain (axis p v) w := by
  unfold value axis gain
  rw [advance_diff]
  push_cast
  ring

theorem flat (t : SectionsOf A g s p k b l n) (i : ℕ) (hi : i ≤ b) :
    (t.enter i).1 = (t.leave i).1 :=
  Over.flat (π := Prod.fst) (fun _ _ e => (pruned_info A g.rp g.large g.dirs e.1).1)
    (t.inner i hi)

theorem on_block (t : SectionsOf A g s p k b l n) (i : ℕ) (hi : i < b)
    (start : ready A d p (t.enter i)) (stop : ready A d p (t.enter (i+1))) :
    Attach.length m ν f d ≤ t.price i ∧
    ∃ w : ℤ, (t.enter (i+1)).1 = advance (t.enter i).1 w := by
  obtain ⟨u,hu⟩ := start
  obtain ⟨v,hv⟩ := stop
  obtain ⟨e,_,⟨he,hf⟩|⟨he,hf⟩⟩ := t.cross i hi
  · rw [hf] at hv
    have eq : A.port e.2 = ((A.port p.2.1).1,v) := Attach.port_inj d false hv
    have dest : (t.leave i).2 = Attach.port d true ((A.port p.2.1).1,v) := by
      rw [he,← eq]; rfl
    refine ⟨?_,e.2,?_⟩
    · obtain ⟨π,es,et,run⟩ := localize A g (t.inner i hi.le)
      by_cases short : t.price i ≤ Attach.length m ν f d
      · exact (Attach.claim_A_9 g.inner (a := (A.port p.2.1).1) (i := u) (j := v)
          (fun j hj => (run j hj).1) (es.trans hu) (et.trans dest) short).1.ge
      · omega
    · rw [flat A t i hi.le,he,hf]; rfl
  · rw [hf] at hv
    change Attach.port d true (A.port e.2) = _ at hv
    simp [Attach.port] at hv

end
end OptimalInner.Obstacle

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe Move
noncomputable section

variable {m ν f d ψ k b l n : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν} {g : Good m ν f d ψ a r c h}

def grade (u v : Prop) : Kind := by
  classical
  exact if v then if u then .sameStripe else .wrong else .costly

theorem grade_spec (u v : Prop) :
    (grade u v = .costly ↔ ¬v) ∧ (grade u v = .wrong ↔ ¬u ∧ v) ∧
    (grade u v = .sameStripe ↔ u ∧ v) := by
  classical
  by_cases hu : u <;> by_cases hv : v <;> simp [grade,hu,hv]

def step (t : SectionsOf A g s p k b l n) (i : ℕ) : Entry :=
  ⟨grade (ready A d p (t.enter i)) (ready A d p (t.enter (i+1))),
   16*(c:ℝ)^3*excess p.2.1 p.2.2 ψ (Attach.length m ν f d) ((ψ:ℝ)+t.price i)
    (value p (t.enter (i+1)).1 - value p (t.enter i).1)⟩

def unitCost (p : Label) (ψ : ℕ) := D p.2.1 p.2.2 * ψ

theorem scaled_fwd {R C X Y P L W Z : ℝ} {bad : Prop} (hp : Params R C X Y P L)
    (le : P ≤ Z) (far : bad → 7*R ≤ 16*C*(W-X) ∨ 7*R ≤ 16*C*(X-W)) :
    (bad → C*(D X Y*P) ≤ 16*C^3*excess X Y P L Z (gain X W)) ∧
    -(16*(D X Y*P)) ≤ 16*C^3*excess X Y P L Z (gain X W) := by
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left (far_sink hp (far h) le)
      (show 0 ≤ C by linarith [hp.cp])]
  · linarith only [near hp le W]

theorem scaled_back {R C X Y P L W Z : ℝ} {bad : Prop} (hp : Params R C X Y P L)
    (le : P ≤ Z) (lo : R/2 ≤ W) (hi : W ≤ R) :
    (bad → C*(D X Y*P) ≤ 16*C^3*excess X Y P L Z (-gain X W)) ∧
    -(16*(D X Y*P)) ≤ 16*C^3*excess X Y P L Z (-gain X W) := by
  have step' := backward hp lo hi le
  have hc : 0 ≤ C := by linarith [hp.cp]
  have nonneg := mul_nonneg (den hp).1.le hp.pipe.le
  have size : C ≤ 16*C^3 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show (0:ℝ) ≤ 4 by norm_num) hp.cp 2) hc
    linarith
  have aux := (mul_le_mul_of_nonneg_right size nonneg).trans
    (mul_le_mul_of_nonneg_left step' (hc.trans size))
  exact ⟨fun _ => aux,by linarith only [aux,nonneg,mul_nonneg hc nonneg]⟩

theorem one_step (hd : p ∈ family a r (labels c h))
    (t : SectionsOf A g s p k b l n)
    (hp : Params r c p.2.1 p.2.2 ψ (Attach.length m ν f d))
    (i : ℕ) (hi : i < b) :
    ((step A t i).kind = .costly → c*unitCost p ψ ≤ (step A t i).cost) ∧
      -(16*unitCost p ψ) ≤ (step A t i).cost := by
  have le : (ψ:ℝ) ≤ ψ + (t.price i : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨e,he,move⟩ := t.cross i hi
  have ha : e ∈ arcs a r (labels c h) := he
  have hc := (arc_info g.rp g.large g.dirs ha).2.2
  simp only [step,unitCost, (grade_spec _ _).1]
  rw [flat A t i hi.le]
  rcases move with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v]
    change (¬ready A d p (receive A d e) → _ ≤ 16*(c:ℝ)^3*excess _ _ _ _ _
      (value p (advance e.1 e.2)-value p e.1)) ∧ _ ≤ 16*(c:ℝ)^3*excess _ _ _ _ _
      (value p (advance e.1 e.2)-value p e.1)
    rw [value_step]
    have far (bad : ¬ready A d p (receive A d e)) :
        7*(r:ℝ) ≤ 16*c*((e.2:ℝ)-axis p e.1) ∨
        7*(r:ℝ) ≤ 16*c*((axis p e.1:ℝ)-e.2) := by
      apply far_letter A g.cp g.hp g.rad _ (letter_arc ha)
      · intro eq
        rw [axis,port_of_coord A hd] at eq
        apply bad
        refine ⟨(A.port e.2).2,?_⟩
        rw [← eq]; rfl
      · obtain ⟨hx,hy⟩ := alpha c h _ (family_iff.mp hd).1.2
        unfold axis coord
        split <;> assumption
    by_cases hs : e.1.side = false
    · simp only [axis,coord,hs,Bool.false_eq_true,↓reduceIte] at far ⊢
      exact scaled_fwd hp le far
    · have yes : e.1.side = true := by cases hside : e.1.side <;> simp_all
      simp only [axis,coord,yes,↓reduceIte] at far ⊢
      simpa only [excess,D,add_comm ((p.2.2:ℝ)^2) ((p.2.1:ℝ)^2)] using scaled_fwd (swap hp) le far
  · rw [u,v]
    have neg : value p e.1 - value p (advance e.1 e.2) = -gain (axis p e.1) e.2 := by
      rw [← value_step]; ring
    simp only [pipes,receive,send,root,neg]
    have lo : (r:ℝ)/2 ≤ e.2 := by
      apply (div_le_iff₀ (by norm_num)).mpr
      rw [mul_comm]; exact_mod_cast hc.1
    have up : (e.2:ℝ) ≤ r := by exact_mod_cast hc.2
    unfold axis coord
    split
    · simpa only [excess,D,add_comm ((p.2.2:ℝ)^2) ((p.2.1:ℝ)^2)] using
        scaled_back (bad := ¬ready A d p (e.1,Attach.port d true (A.port e.2))) (swap hp) le lo up
    · exact scaled_back hp le lo up

end
end OptimalInner.Obstacle

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe Move
noncomputable section

variable {m ν f d ψ k b l n : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν} {g : Good m ν f d ψ a r c h}

theorem two_steps (t : SectionsOf A g s p k b l n)
    (hp : Params r c p.2.1 p.2.2 ψ (Attach.length m ν f d))
    (i : ℕ) (hi : i+1 < b) :
    ((step A t (i+1)).kind = .wrong → (step A t i).kind = .costly) ∧
    ((step A t i).kind = .sameStripe → (step A t (i+1)).kind = .sameStripe →
      0 ≤ (step A t i).cost + (step A t (i+1)).cost) := by
  simp only [step,(grade_spec _ _).1,(grade_spec _ _).2.1,(grade_spec _ _).2.2]
  refine ⟨fun h => h.1,?_⟩
  intro f₁ f₂
  obtain ⟨l₁,w,eq⟩ := on_block A t i (by omega) f₁.1 f₁.2
  obtain ⟨l₂,z,eq'⟩ := on_block A t (i+1) hi f₂.1 f₂.2
  have low : (ψ:ℝ)+Attach.length m ν f d ≤ ψ + (t.price i:ℝ) := by exact_mod_cast Nat.add_le_add_left l₁ ψ
  have low' : (ψ:ℝ)+Attach.length m ν f d ≤ ψ + (t.price (i+1):ℝ) := by exact_mod_cast Nat.add_le_add_left l₂ ψ
  rw [← mul_add,eq',value_step,eq,value_step]
  apply mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [hp.cp]) _))
  unfold axis coord
  rw [side_advance]
  cases (t.enter i).1.side
  · exact same_pair hp low low' w z
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    simpa only [excess,D,add_comm ((p.2.2:ℝ)^2) ((p.2.1:ℝ)^2)] using same_pair (swap hp) low low' w z

theorem balanced (x y : ℤ) (v : Vertex) (u : ℕ) :
    score x y (track x y v (2*u)) - score x y v = (u:ℤ)*(x^2+y^2) := by
  induction u with
  | zero => simp [track]
  | succ u ih =>
    rw [Nat.mul_succ,track_add,two]
    unfold score at *
    push_cast
    linarith only [ih]

theorem balance (t : SectionsOf A g s p k b l n) (hk : ∃ u, k = 2*u) :
    2*(value p (t.enter b).1-value p (t.enter 0).1) = (k:ℝ)*D p.2.1 p.2.2 := by
  rw [flat A t b le_rfl,t.last,t.first]
  change 2*(value p (atV p (k+1))-value p (atV p 1)) = _
  obtain ⟨u,rfl⟩ := hk
  unfold atV value D
  rw [Nat.add_comm (2*u),track_add,← Int.cast_sub,balanced]
  push_cast
  ring

theorem sum_limit (t : SectionsOf A g s p k b l n) :
    (∑ i ∈ Finset.range b, ((ψ:ℝ)+t.price i)) ≤ n := by
  have len := t.length
  rw [Finset.sum_range_succ] at len
  change ψ*b+((∑ i ∈ Finset.range b, t.price i)+t.price b) = n at len
  have bound : (∑ i ∈ Finset.range b, (ψ+t.price i)) ≤ n := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
    omega
  exact_mod_cast bound

theorem cheap (t : SectionsOf A g s p k b l n)
    (hp : Params r c p.2.1 p.2.2 ψ (Attach.length m ν f d))
    (hk : ∃ u, k = 2*u) {δ : ℕ} (gap : 32*c^2*(δ:ℤ) < ψ)
    (short : n ≤ k*(Attach.length m ν f d+ψ)+δ) :
    2*(∑ i ∈ Finset.range b, (step A t i).cost) < c*unitCost p ψ := by
  have limit : (∑ i ∈ Finset.range b, ((ψ:ℝ)+t.price i)) ≤
      (k:ℝ)*(Attach.length m ν f d+ψ)+δ :=
    (sum_limit A t).trans (by exact_mod_cast short)
  have pos : 0 < (c:ℝ) := by linarith [hp.cp]
  have big : 32*(c:ℝ)^2*δ < ψ := by exact_mod_cast gap
  have endpt := balance A t hk
  simp only [step,excess,unitCost]
  rw [← Finset.mul_sum,telescope _ _ (fun i => value p (t.enter i).1)
    (fun i => (ψ:ℝ)+t.price i)]
  have h₁ := mul_le_mul_of_nonneg_left limit
    (mul_nonneg (pow_nonneg pos.le 3) (den hp).1.le)
  have h₂ := mul_lt_mul_of_pos_left big (mul_pos pos (den hp).1)
  have h₃ := congrArg (fun z : ℝ => (c:ℝ)^3*((ψ:ℝ)+Attach.length m ν f d)*z) endpt
  linarith only [h₁,h₂,h₃]

end
end OptimalInner.Obstacle

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe Move
noncomputable section

variable {m ν f d ψ k b l n δ : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν} {g : Good m ν f d ψ a r c h}

theorem all_ready (hd : p ∈ family a r (labels c h)) (t : SectionsOf A g s p k b l n)
    (hp : Params r c p.2.1 p.2.2 ψ (Attach.length m ν f d))
    (hc : 128 ≤ c) (hk : ∃ u, k = 2*u) (gap : 32*c^2*(δ:ℤ) < ψ)
    (short : n ≤ k*(Attach.length m ν f d+ψ)+δ) :
    ∀ i ≤ b, ready A d p (t.enter i) := by
  have pos : 0 ≤ unitCost p ψ := (mul_pos (den hp).1 hp.pipe).le
  have hL : 0 ≤ 16*unitCost p ψ := mul_nonneg (by norm_num) pos
  have large : 8*(16*unitCost p ψ) ≤ c*unitCost p ψ := by
    linarith only [mul_le_mul_of_nonneg_right (show (128:ℝ) ≤ c by exact_mod_cast hc) pos]
  have ok := entries_valid b (step A t) (one_step A hd t hp) (two_steps A t hp)
  have good := no_costly b (step A t) hL large ok (cheap A t hp hk gap short)
  rintro (_|i) hi
  · exact first_ready A hd t
  · by_contra bad
    exact good i hi ((grade_spec _ _).1.mpr bad)

theorem crossings_bound (t : SectionsOf A g s p k b l n)
    (ok : ∀ i ≤ b, ready A d p (t.enter i)) (gap : δ < ψ)
    (short : n ≤ k*(Attach.length m ν f d+ψ)+δ) : b ≤ k := by
  have each (i : ℕ) (hi : i ∈ Finset.range b) : Attach.length m ν f d ≤ t.price i := by
    have lt := Finset.mem_range.mp hi
    exact (on_block A t i lt (ok i lt.le) (ok _ lt)).1
  have total := Finset.sum_le_sum each
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at total
  have len := t.length
  rw [Finset.sum_range_succ] at len
  change ψ*b+((∑ i ∈ Finset.range b, t.price i)+t.price b) = n at len
  by_contra! many
  have low := Nat.mul_le_mul_right (Attach.length m ν f d+ψ) (show k+1 ≤ b from many)
  linarith only [low,total,len,short,gap,Nat.zero_le (t.price b),Nat.zero_le (Attach.length m ν f d)]

theorem track_shift (p : Label) (i : ℕ) :
    atV p (i+1) = track p.2.1 p.2.2 (atV p 1) i := by
  rw [Nat.add_comm]; exact track_add _ _ _ _ _

theorem rigidity (g : Good m ν f d ψ a r c h)
    (hc : 128 ≤ c) (hk : ∃ u, k = 2*u) (gap : 32*c^2*(δ:ℤ) < ψ)
    (small : 8*c^3*(Attach.length m ν f d : ℤ) ≤ ψ) : Rigid A g k δ := by
  intro s p hd b l n t short
  have hp := parameters g hc hd small
  have ok := all_ready A hd t hp hc hk gap short
  have dlt : δ < ψ := by
    have one : 1 ≤ 32*c^2 := by nlinarith
    have le := mul_le_mul_of_nonneg_right one (Int.natCast_nonneg δ)
    omega
  have bound := crossings_bound A t ok dlt short
  obtain ⟨w,start,stop⟩ := (over A a r d g.pipe).projected
    (fun _ _ e => (pruned_info A g.rp g.large g.dirs e.1).1) t
  have hw : Walk r (fun i => (t.enter i).1) b := by
    intro i hi
    rcases w i hi with ⟨z,he,e⟩|⟨z,he,e⟩
    · exact ⟨z,(arc_info g.rp g.large g.dirs he).2.2,Or.inl e⟩
    · exact ⟨z,(arc_info g.rp g.large g.dirs he).2.2,Or.inr e⟩
  change (t.enter 0).1 = atV p 1 at start
  change (t.enter b).1 = atV p (k+1) at stop
  rw [track_shift p k] at stop
  obtain ⟨hx,hy⟩ := g.dirs _ (family_iff.mp hd).1.2
  obtain ⟨eq,path⟩ := unique_shortest g.rp hx hy hw start stop bound
  exact ⟨eq,fun i hi => (path i (hi.trans bound)).trans (track_shift p i).symm⟩

end
end OptimalInner.Obstacle
