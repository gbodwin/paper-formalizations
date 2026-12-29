import Additive

/-! Page 11, footnote 1. We allow either Δ actual steps or Δ internal vertices.
The previous rounded index needs an adjustment to the parity of the active coordinate.
Every packed edge then changes the adjusted index by exactly one. -/
namespace AdditiveLB.Shorter
open SimpleGraph Classical
noncomputable section

class Convention where
  extra : ℕ
  small : extra ≤ 1

abbrev steps : Convention := ⟨0, by decide⟩
abbrev internal : Convention := ⟨1, by decide⟩

variable [c : Convention]
def radius (k : ℕ) := 2*k + c.extra
abbrev Node (V P : Type) (k : ℕ) := Arc V P k × Fin (radius k + 1)
variable {V P : Type} {k : ℕ} (B : Base V P k) (r : P × P)
variable (a b : Arc V P k)

def left : Node V P k := (a,⟨0,Nat.succ_pos _⟩)
def right : Node V P k := (a,⟨radius k,Nat.lt_succ_self _⟩)

theorem apart : right a ≠ left b := by
  intro h
  have t := congrArg (fun x : Node V P k ↦ x.2.val) h
  have hk := Nat.zero_lt_of_lt a.2.2.1.isLt
  simp [right,left,radius] at t
  omega

variable (M : Set (P × P))
inductive Link : Node V P k → Node V P k → Prop
  | step (x y : Node V P k) (e : x.1 = y.1) (h : x.2.val + 1 = y.2.val) : Link x y
  | start (a b : Arc V P k) (e : origin B a = origin B b) : Link (left a) (left b)
  | finish (a b : Arc V P k) (e : dest B a = dest B b) : Link (right a) (right b)
  | turn (a b : Arc V P k) (e : dest B a = origin B b) (on : tag a b ∈ M) :
      Link (right a) (left b)

def graph : SimpleGraph (Node V P k) where
  Adj x y := x ≠ y ∧ (Link B M x y ∨ Link B M y x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def src (hk : 0 < k) := left (X B r ⟨0,hk⟩)
def tgt (hk : 0 < k) := right (Y B r ⟨k-1,by omega⟩)
def cost (k : ℕ) := 2*k*(radius k + 1) - 1

theorem short_link {x y : Node V P k} (h : Link B M x y) :
    (graph B M).edist x y ≤ ↑(1 : ℕ) := by
  rw [Nat.cast_one, edist_le_one_iff_adj_or_eq]
  by_cases e : x = y
  · exact Or.inr e
  exact Or.inl ⟨e,Or.inl h⟩

theorem segment (a : Arc V P k) :
    (graph B M).edist (left a) (right a) ≤ ↑(radius k) := by
  suffices t : ∀ i (hi : i ≤ radius k),
      (graph B M).edist (left a) (a,⟨i,Nat.lt_succ_of_le hi⟩) ≤ ↑i from t _ le_rfl
  intro i hi
  induction i with
  | zero => simp [left]
  | succ i ih =>
    exact concat (ih (by omega)) (short_link B M (.step _ _ rfl rfl))

theorem cheap (hk : 0 < k) (on : r ∈ M) :
    (graph B M).edist (src B r hk) (tgt B r hk) ≤ ↑(cost k) := by
  have path (i : ℕ) (hi : i < k) :
      (graph B M).edist (src B r hk) (right (Y B r ⟨i,hi⟩)) ≤
        ↑(2*i*(radius k+1) + radius k + 1 + radius k) := by
    have pre : (graph B M).edist (src B r hk) (right (X B r ⟨i,hi⟩)) ≤
        ↑(2*i*(radius k+1) + radius k) := by
      induction i with
      | zero =>
        rw [mul_zero,zero_mul,zero_add]
        exact segment B M _
      | succ i ih =>
        have turn1 := short_link B M (Link.turn (X B r ⟨i,by omega⟩)
          (Y B r ⟨i,by omega⟩) rfl on)
        have turn2 := short_link B M (Link.turn (Y B r ⟨i,by omega⟩)
          (X B r ⟨i+1,hi⟩) rfl on)
        have h := concat (concat (concat (concat (ih (by omega)) turn1)
          (segment B M _)) turn2) (segment B M _)
        convert h using 2
        ring
    exact concat (concat pre (short_link B M (Link.turn _ (Y B r ⟨i,hi⟩) rfl on)))
      (segment B M _)
  have h := path (k-1) (by omega)
  have e : 2*(k-1)*(radius k+1) + radius k + 1 + radius k = cost k := by
    unfold cost
    have g : 2*k*(radius k+1) = 2*(k-1)*(radius k+1) + 2*(radius k+1) := by
      conv => lhs; arg 1; arg 2; rw [show k = k-1+1 by omega]
      ring
    omega
  rw [e] at h
  exact h


open Exact in
def adjusted (z : Outer V) : ℕ :=
  let i := index B r z
  if decide (i%2 = 1) = z.1 then i else i+1

omit c in
theorem at_path (hk : 0 < k) (i : ℕ) (hi : i ≤ 2*k) :
    adjusted B r (rho B r i) = i := by
  simp only [adjusted,Exact.index_rho B r hk i hi]
  simp [rho]

omit c in
theorem phase (x y : Outer V) (h : (packed B).Adj x y) : x.1 ≠ y.1 := by
  obtain ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;> cases e : a.1 <;> simp [origin,dest,e]

omit c in
theorem parity (x y : Outer V) (h : (packed B).Adj x y) :
    adjusted B r x + 1 = adjusted B r y ∨ adjusted B r y + 1 = adjusted B r x := by
  have t := Exact.adjacent B r x y h
  have u := Exact.adjacent B r y x h.symm
  have f := phase B x y h
  unfold adjusted
  cases ex : x.1 <;> cases ey : y.1 <;> simp [ex,ey] at f ⊢ <;> split_ifs <;> omega

open Exact in
omit c in
theorem entry (x y : Outer V) (h : (packed B).Adj x y)
    (no : onPath B r y → index B r y ≤ index B r x) (w : onPath B r y) :
    adjusted B r y + 1 = adjusted B r x := by
  have g := no w
  have h1 : index B r x ≤ adjusted B r x := by unfold adjusted; dsimp; split <;> omega
  have h2 : index B r y = adjusted B r y := by
    obtain ⟨i,hi,rfl⟩ := w
    have hk : 0 < k := by obtain ⟨a,_⟩ := h; exact Nat.zero_lt_of_lt a.2.2.1.isLt
    rw [at_path B r hk _ hi,index_rho B r hk i hi]
  have := parity B r x y h
  omega

open Exact (onPath marked markX markY into reverse_into owns)
variable (m : ℕ)
def height (z : Outer V) :=
  adjusted B r z * radius k + (if onPath B r z then m * adjusted B r z else 0)

theorem canonical (hk : 0 < k) (i : ℕ) (hi : i ≤ 2*k) :
    height B r m (rho B r i) = i * (radius k+m) := by
  have inPath : onPath B r (rho B r i) := ⟨i,hi,rfl⟩
  rw [height,ite_eq_left inPath,at_path B r hk i hi,Nat.mul_add,Nat.mul_comm m]

theorem inactive (hm : m ≤ 2) (x y : Outer V) (e : (packed B).Adj x y)
    (h : onPath B r y → Exact.index B r y ≤ Exact.index B r x) :
    height B r m y ≤ height B r m x + radius k := by
  unfold height
  by_cases t : onPath B r y
  · have u := entry B r x y e h t
    rw [ite_eq_left t]
    rw [← u,Nat.succ_mul]
    obtain ⟨j,hj,rfl⟩ := t
    have hk : 0 < k := by obtain ⟨a,_⟩ := e; exact Nat.zero_lt_of_lt a.2.2.1.isLt
    have w := Nat.mul_le_mul hm ((at_path B r hk j hj).le.trans hj)
    unfold radius at *
    omega
  · rw [ite_eq_right t]
    have z := parity B r x y e
    have v := Nat.mul_le_mul_right (radius k) (show adjusted B r y ≤ adjusted B r x + 1 by omega)
    rw [Nat.succ_mul] at v
    omega

def enter (a : Arc V P k) := height B r m (origin B a) + if marked B r a then m else 1
def leave (a : Arc V P k) := height B r m (dest B a) + if marked B r a then 0 else 1

theorem arc_bound (hm : m ≤ 2) (a : Arc V P k) :
    leave B r m a ≤ enter B r m a + radius k ∧
    enter B r m a ≤ leave B r m a + radius k := by
  unfold enter leave
  by_cases h : marked B r a
  · rw [ite_eq_left h,ite_eq_left h]
    obtain ⟨i,hi,x,y⟩ := h
    have hk := Nat.zero_lt_of_lt a.2.2.1.isLt
    rw [x,y,canonical B r m hk _ hi,canonical B r m hk _ hi.le,Nat.succ_mul]
    omega
  · rw [ite_eq_right h,ite_eq_right h]
    have e : (packed B).Adj (origin B a) (dest B a) := ⟨a,.inl ⟨rfl,rfl⟩⟩
    have f := inactive B r m hm _ _ e (by
      rintro ⟨i,hi,t⟩
      exact le_of_not_gt (fun l ↦ h (into B r a i hi t l)))
    have b := inactive B r m hm _ _ e.symm (by
      rintro ⟨i,hi,t⟩
      exact reverse_into B r a i hi t)
    omega

def phi (x : Node V P k) :=
  min (enter B r m x.1 + x.2.val) (leave B r m x.1 + (radius k - x.2.val))

theorem start (hm : m ≤ 2) (a : Arc V P k) : phi B r m (left a) = enter B r m a := by
  simp [phi,left,min_eq_left (arc_bound B r m hm a).2]

theorem finish (hm : m ≤ 2) (a : Arc V P k) : phi B r m (right a) = leave B r m a := by
  simp [phi,right,min_eq_right (arc_bound B r m hm a).1]


/-- Only turns on the actual canonical route are critical. Equality of the
incident endpoints forces consecutive indices by Exact.consecutive. -/
def critical : Set (Sym2 (Node V P k)) :=
  {e | ∃ a b, marked B r a ∧ marked B r b ∧ dest B a = origin B b ∧ e = s(right a,left b)}

theorem recognized (a b : Arc V P k) (w : dest B a = origin B b) :
    s(right a,left b) ∈ critical B r ↔
      s(AdditiveLB.right a,AdditiveLB.left b) ∈ Exact.turns B r := by
  constructor
  · rintro ⟨u,v,hu,hv,_,e⟩
    rcases Sym2.eq_iff.mp e with ⟨x,y⟩|⟨x,_⟩
    · have h : a = u := congrArg Prod.fst x
      have t : b = v := congrArg Prod.fst y
      subst u; subst v
      exact Exact.consecutive B r a b w hu hv
    · exact absurd x (apart _ _)
  · rintro ⟨u,v,i,hu,hv,e⟩
    rcases Sym2.eq_iff.mp e with ⟨x,y⟩|⟨x,_⟩
    · have h : a = u := congrArg Prod.fst x
      have t : b = v := congrArg Prod.fst y
      subst u; subst v
      exact ⟨a,b,⟨i,hu⟩,⟨i+1,hv⟩,w,rfl⟩
    · exact absurd x (AdditiveLB.apart _ _)

theorem local_step (hm : m ≤ 2) {x y : Node V P k} (l : Link B M x y)
    (safe : m = 1 ∨ r ∉ M ∨ s(x,y) ∉ critical B r) :
    phi B r m y ≤ phi B r m x + 1 ∧ phi B r m x ≤ phi B r m y + 1 := by
  cases l with
  | step x y eq h =>
    unfold phi
    rw [eq]
    omega
  | start a b eq =>
    rw [start B r m hm,start B r m hm]
    unfold enter
    rw [eq]
    split_ifs <;> omega
  | finish a b eq =>
    rw [finish B r m hm,finish B r m hm]
    unfold leave
    rw [eq]
    split_ifs <;> omega
  | turn a b eq on =>
    rw [start B r m hm,finish B r m hm]
    unfold leave enter
    rw [eq]
    split_ifs with h g
    · have := safe.resolve_right (fun t ↦ t.elim
        (fun u ↦ u ((hit_tag B a b r eq (owns B r g) (owns B r h)) ▸ on))
        (fun u ↦ u ⟨a,b,g,h,eq,rfl⟩))
      omega
    all_goals omega

theorem lower (hk : 0 < k) (hm : m ≤ 2) (H : SimpleGraph (Node V P k))
    (sub : H ≤ graph B M)
    (safe : m = 1 ∨ r ∉ M ∨ Disjoint H.edgeSet (critical B r)) :
    ↑(2*k*(radius k+m)-m) ≤ H.edist (src B r hk) (tgt B r hk) := by
  apply lipschitz (phi B r m)
  · intro x y e
    have h : m = 1 ∨ r ∉ M ∨ s(x,y) ∉ critical B r :=
      safe.imp_right (fun z ↦ z.imp_right (fun t ↦ Set.disjoint_left.mp t (H.mem_edgeSet.mpr e)))
    rcases (sub e).2 with l|l
    · exact (local_step B r M m hm l h).1
    · exact (local_step B r M m hm l (by rwa [Sym2.eq_swap])).2
  unfold src tgt
  rw [start B r m hm,finish B r m hm,enter,leave,ite_eq_left (markX B r _),
    ite_eq_left (markY B r _)]
  have x : origin B (X B r ⟨0,hk⟩) = rho B r 0 := rfl
  have y : dest B (Y B r ⟨k-1,by omega⟩) = rho B r (2*k) := by
    simp [dest,Y,rho,show k-1+1=k by omega,show (2*k+1)/2=k by omega]
  rw [x,y,canonical B r m hk _ (Nat.zero_le _),canonical B r m hk _ le_rfl,zero_mul]
  have t := Nat.le_mul_of_pos_left (radius k+m) (by omega : 0 < 2*k)
  omega


theorem enabled (hk : 0 < k) (on : r ∈ M) :
    (graph B M).edist (src B r hk) (tgt B r hk) = ↑(cost k) :=
  le_antisymm (cheap B r M hk on) (lower B r M 1 hk (by decide) _ le_rfl (.inl rfl))

theorem expensive (hk : 0 < k) (off : r ∉ M) :
    ↑(cost k + (2*k-1)) ≤ (graph B M).edist (src B r hk) (tgt B r hk) := by
  have eq : cost k + (2*k-1) = 2*k*(radius k+2)-2 := by
    unfold cost
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  rw [eq]
  exact lower B r M 2 hk le_rfl _ le_rfl (.inr (.inl off))

/-- The p. 14 operation applied to short chains. T lists disabled pairs. -/
def deleted (T : Set (P × P)) :=
  (graph B Set.univ).deleteEdges {e | ∃ q ∈ T, e ∈ critical B q}

theorem exact_mask (hk : 0 < k) (T : Set (P × P)) :
    let d := (deleted B T).edist (src B r hk) (tgt B r hk)
    (r ∉ T → d = ↑(cost k)) ∧ (r ∈ T → ↑(cost k+(2*k-1)) ≤ d) := by
  have sub : deleted B T ≤ graph B Set.univ := deleteEdges_le _
  constructor
  · intro on
    have keep : graph B Tᶜ ≤ deleted B T := by
      intro x y h
      have lift {x y} : Link B Tᶜ x y → Link B Set.univ x y := by
        intro t
        cases t with
        | step _ _ u v => exact .step _ _ u v
        | start _ _ u => exact .start _ _ u
        | finish _ _ u => exact .finish _ _ u
        | turn _ _ u _ => exact .turn _ _ u (Set.mem_univ _)
      apply deleteEdges_adj.mpr
      refine ⟨⟨h.1,h.2.imp lift lift⟩,?_⟩
      rintro ⟨q,hq,a,b,ha,hb,eq,e⟩
      have t : (graph B Tᶜ).Adj (right a) (left b) :=
        (graph B Tᶜ).mem_edgeSet.mp (e ▸ (graph B Tᶜ).mem_edgeSet.mpr h)
      have g := hit_tag B a b q eq (owns B q ha) (owns B q hb)
      have cross {u v} (l : Link B Tᶜ u v)
          (w : u = right a ∧ v = left b ∨ v = right a ∧ u = left b) : False := by
        cases l with
        | step x y _ f =>
          have := Nat.zero_lt_of_lt a.2.2.1.isLt
          rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [right,left,radius] at f
          omega
        | start u v _ =>
          rcases w with ⟨z,_⟩|⟨z,_⟩ <;> exact absurd z.symm (apart _ _)
        | finish u v _ =>
          rcases w with ⟨_,z⟩|⟨_,z⟩ <;> exact absurd z (apart _ _)
        | turn u v _ ok =>
          rcases w with ⟨x,y⟩|⟨x,_⟩
          · have hx : u = a := congrArg Prod.fst x
            have hy : v = b := congrArg Prod.fst y
            subst u; subst v
            exact ok (g.symm ▸ hq)
          · exact absurd x.symm (apart _ _)
      exact t.2.elim (fun l ↦ cross l (.inl ⟨rfl,rfl⟩)) (fun l ↦ cross l (.inr ⟨rfl,rfl⟩))
    exact le_antisymm ((edist_anti keep).trans (cheap B r Tᶜ hk on))
      (lower B r Set.univ 1 hk (by decide) _ sub (.inl rfl))
  · intro off
    have safe : Disjoint (deleted B T).edgeSet (critical B r) := by
      apply Set.disjoint_left.mpr
      intro e h t
      rw [deleted,edgeSet_deleteEdges] at h
      exact h.2 ⟨r,off,t⟩
    have eq : cost k + (2*k-1) = 2*k*(radius k+2)-2 := by
      unfold cost
      simp only [Nat.mul_add,Nat.mul_one]
      omega
    rw [eq]
    exact lower B r Set.univ 2 hk le_rfl _ sub (.inr (.inr safe))

/-- Only enabled turns of a subgraph are needed to cover all its edges. -/
def used (H : SimpleGraph (Node V P k)) : Set (P × P) :=
  {r | ∃ a b : Arc V P k, H.Adj (right a) (left b) ∧ tag a b = r}

theorem coverage {H : SimpleGraph (Node V P k)} (h : H ≤ graph B Set.univ) :
    H ≤ graph B (used H) := by
  have upgrade {x y} (e : H.Adj x y) (l : Link B Set.univ x y) : Link B (used H) x y := by
    cases l with
    | step _ _ e t => exact .step _ _ e t
    | start _ _ g => exact .start _ _ g
    | finish _ _ g => exact .finish _ _ g
    | turn a b t _ => exact .turn a b t ⟨a,b,e,rfl⟩
  intro x y e
  exact ⟨e.ne,(h e).2.imp (upgrade e) (upgrade e.symm)⟩

theorem bill [Finite V] [Finite P] (H : SimpleGraph (Node V P k))
    (all : ∀ r, r ∈ used H) : Nat.card P ^ 2 ≤ Nat.card H.edgeSet := by
  unfold used at all
  change ∀ r, ∃ a b, H.Adj (right a) (left b) ∧ tag a b = r at all
  choose a b e t using all
  let f : P × P → H.edgeSet := fun r ↦ ⟨s(right (a r),left (b r)),e r⟩
  rw [sq,← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro r u eq
  rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with ⟨ha,hb⟩|⟨ha,_⟩
  · have ta : a r = a u := congrArg Prod.fst ha
    have tb : b r = b u := congrArg Prod.fst hb
    exact (t r).symm.trans ((congrArg₂ tag ta tb).trans (t u))
  · exact absurd ha (apart _ _)

/-- Finite form of Theorems 1 and 4. The witness has finite original distance. -/
theorem spanner [Finite V] [Finite P] (hk : 0 < k) (H : SimpleGraph (Node V P k))
    (h : H ≤ graph B Set.univ) (small : Nat.card H.edgeSet < Nat.card P ^ 2) :
    ∃ x y, (graph B Set.univ).edist x y ≤ ↑(cost k) ∧
      ↑(cost k + (2*k-1)) ≤ H.edist x y := by
  obtain ⟨r,off⟩ : ∃ r, r ∉ used H := by
    by_contra! all
    exact small.not_ge (bill H all)
  exact ⟨_,_,cheap B r Set.univ hk (Set.mem_univ r),
    (expensive B r (used H) hk off).trans (edist_anti (coverage B h))⟩

include B
/-- Information bound for arbitrary code alphabets. -/
theorem compression [Fintype P] (hk : 0 < k) {C : Type} [Fintype C]
    (encode : SimpleGraph (Node V P k) → C)
    (decode : C → Node V P k → Node V P k → Option ℝ)
    (e : ℝ) (small : 2*e < ((2*k-1 : ℕ) : ℝ))
    (ok : ∀ G, Accurate G (decode (encode G)) e) :
    2^(Fintype.card P ^ 2) ≤ Fintype.card C := by
  let f (M : Set (P × P)) := encode (graph B M)
  have sub (M N : Set (P × P)) (eq : f M = f N) : M ⊆ N := by
    intro r on
    by_contra off
    have h := cheap B r M hk on
    have l := expensive B r N hk off
    have m := ok (graph B M) (src B r hk) (tgt B r hk)
    have n := ok (graph B N) (src B r hk) (tgt B r hk)
    unfold f at eq
    rw [eq] at m
    cases ans : decode (encode (graph B N)) (src B r hk) (tgt B r hk) with
    | none =>
      simp only [ans] at m
      rw [m] at h
      simp at h
    | some z =>
      simp only [ans] at m n
      obtain ⟨i,hi,mi,_⟩ := m
      obtain ⟨j,hj,_,nj⟩ := n
      rw [hi,ENat.natCast_le_natCast] at h
      rw [hj,ENat.natCast_le_natCast] at l
      have g : (i : ℝ) + ((2*k-1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : i + (2*k-1) ≤ j)
      linarith
  have inj : Function.Injective f := fun _ _ eq ↦ Set.Subset.antisymm (sub _ _ eq) (sub _ _ eq.symm)
  simpa [Fintype.card_set,Fintype.card_prod,sq] using Fintype.card_le_of_injective f inj

theorem bits_lower [Fintype P] (hk : 0 < k) (b : ℕ)
    (encode : SimpleGraph (Node V P k) → Bits b)
    (decode : Bits b → Node V P k → Node V P k → Option ℝ)
    (e : ℝ) (small : 2*e < ((2*k-1 : ℕ) : ℝ))
    (ok : ∀ G, Accurate G (decode (encode G)) e) :
    Fintype.card P ^ 2 ≤ b := by
  have lo := compression B hk encode decode e small ok
  by_contra! h
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ Fintype.card P ^ 2 from h)
  have := count b
  omega
theorem hard [Fintype V] [Fintype P]
    (hk : 0 < k) (size err : ℝ) (hs : size < ↑(Fintype.card P ^ 2))
    (he : 2*err < (k : ℝ)) : Hard (Node V P k) size err := by
  have g : (k : ℝ) ≤ ((2*k-1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2*k-1 by omega)
  constructor
  · refine ⟨graph B Set.univ,fun H sub small ↦ ?_⟩
    have t : Nat.card H.edgeSet < Nat.card P ^ 2 := by
      rw [Nat.card_eq_fintype_card (α := P)]
      exact_mod_cast small.trans_lt hs
    obtain ⟨x,y,l,u⟩ := spanner B hk H sub t
    obtain ⟨w,hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (lt_of_le_of_lt l (ENat.natCast_lt_top _)).ne
    rw [← hw,ENat.natCast_le_natCast] at l
    refine ⟨x,y,w.length,2*k-1,hw.symm,?_,by linarith⟩
    exact le_trans (ENat.natCast_le_natCast.mpr (Nat.add_le_add_right l _)) u
  · intro b hb encode decode
    by_contra! ok
    have t := bits_lower B hk b encode decode err (he.trans_le g) ok
    have h : b < Fintype.card P ^ 2 := by exact_mod_cast hb.trans_lt hs
    omega

omit B
open Box Fintype

abbrev Space (d a b t : ℕ) := Node (Point d (t^a) (t^b)) (Pair d (t^a) (t^b)) (t^a)

theorem space_card (d a b t : ℕ) : card (Space d a b t) =
    2*(t^pn d a b * (t^a * (2^d*(d+2)*t^vn d a b))) * (2*t^a + c.extra + 1) := by
  unfold Space Node Arc
  rw [card_prod,card_prod,card_prod,pairs,card_prod,card_bool,card_fin,card_fin,vertices,radius]

theorem space_bounds (d a b t : ℕ) (ha : 0 < a) (ht : coeff d ≤ t) :
    t ≤ card (Space d a b t) ∧ card (Space d a b t) ≤ t^total d a b := by
  have hc : 0 < coeff d := by unfold coeff; positivity
  have h := hc.trans_le ht
  rw [space_card]
  have hpow := Nat.le_self_pow ha.ne' t
  constructor
  · apply hpow.trans
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^d*(d+2)*t^vn d a b))
      (le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < t^pn d a b))
        (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
          (Nat.le_mul_of_pos_right _ (by positivity))))
  · calc
      _ ≤ 2*(t^pn d a b * (t^a * (2^d*(d+2)*t^vn d a b))) * (8*t^a) :=
        Nat.mul_le_mul_left _ (by have := c.small; omega)
      _ = t^(pn d a b + vn d a b + 2*a) * coeff d := by
        rw [coeff,pow_add,pow_add, mul_comm 2 a, pow_mul]
        ring
      _ ≤ _ := by unfold total; rw [pow_succ]; exact Nat.mul_le_mul_left _ ht

include c
theorem scales (d a b : ℕ) (ha : 0 < a) (hp : 0 < power d a b) (s e : ℝ)
    (hs : (total d a b : ℝ)*s < power d a b) (he : (total d a b : ℝ)*e < a) :
    Family s e := by
  refine ⟨Space d a b, fun C D hc hd ↦ ?_⟩
  obtain ⟨i,hi⟩ := threshold C s _ _ hc hp hs
  obtain ⟨j,hj⟩ := threshold (2*D) e _ _ (by positivity) ha he
  refine ⟨i+j+coeff d+1,fun t ht ↦ ?_⟩
  obtain ⟨lo,up⟩ := space_bounds d a b t ha (by omega)
  have hk : 0 < t^a := pow_pos (by omega) _
  rw [Nat.card_eq_fintype_card]
  refine ⟨inferInstance,lo,hard (build d (t^a) (t^b) hk) hk _ _ ?_ ?_⟩
  · have h := hi t _ (by omega) (by omega) up
    rw [← tags] at h
    exact_mod_cast h
  · rw [← mul_assoc]
    exact hj t _ (by omega) (by omega) up
omit c in
private theorem large (ε : ℝ) (hε : 0 < ε) : ∃ d : ℕ, 1 ≤ d ∧ 4 < (d : ℝ)*ε := by
  obtain ⟨d,h⟩ := exists_nat_gt (4/ε)
  have t := (div_lt_iff₀ hε).mp h
  refine ⟨d,?_,t⟩
  by_contra! hh
  have e : d = 0 := by omega
  simp [e] at t
  linarith

/-- Theorems 1/4 and 2/5 together. Both budgets allow arbitrary fixed
multipliers. The same family works for all of them. -/
theorem four_thirds (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Family (4/3-ε) δ := by
  obtain ⟨d,hd,h⟩ := large ε hε
  have card : (total d 1 d : ℝ) = 3*(d : ℝ)^2+6*d+4 := by
    unfold total pn vn
    push_cast
    ring
  have p : (power d 1 d : ℝ) = 4*(d : ℝ)^2+6*d := by
    unfold power pn
    push_cast
    ring
  have ht : (0 : ℝ) < total d 1 d := by rw [card]; positivity
  refine ⟨1 / (2 * (total d 1 d : ℝ)),by positivity,
    scales d 1 d (by decide) (by unfold power pn; positivity) _ _ ?_ ?_⟩
  · rw [card,p]
    have hr : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_lt_mul_of_pos_left h (show (0 : ℝ) < d by linarith)]
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    linarith

/-- Theorems 3/6. With two horizontal coordinates, k=t^(2j), m=t^(3j+1)
the vertex exponent is bounded by 44j+11 and the bit exponent is 44j+12. -/
theorem one_twenty_second (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Family (1+δ) (1/22-ε) := by
  obtain ⟨j,hj,h⟩ := large ε hε
  let a := 2*j
  let b := 3*j+1
  have card : (total 2 a b : ℝ) = 44*(j : ℝ)+11 := by
    unfold total pn vn a b
    push_cast
    ring
  have p : (power 2 a b : ℝ) = 44*(j : ℝ)+12 := by
    unfold power pn a b
    push_cast
    ring
  have ht : (0 : ℝ) < total 2 a b := by rw [card]; positivity
  refine ⟨1 / (2 * (total 2 a b : ℝ)),by positivity,
    scales 2 a b (by unfold a; omega) (by unfold power pn a b; positivity) _ _ ?_ ?_⟩
  · rw [mul_add,mul_one,← mul_div_assoc,← lt_sub_iff_add_lt',
      div_lt_iff₀ (by positivity),p,card]
    linarith
  · rw [card]
    unfold a
    push_cast
    nlinarith
end
end AdditiveLB.Shorter
