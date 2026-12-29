import ReachabilityPreservers.TreeDensity
namespace ReachabilityPreservers.MDGC
open Finset
variable {V : Type*} [LinearOrder V] {h : ℕ} {t : Tree V} {Q G : Graph V} {r : V}

/-- In this representation each gate weight is absolute LP capacity.
Capacities may be taken nonincreasing on every root-to-leaf path. -/
def nested (p : ℚ) : Tree V → Prop
  | .nil | .leaf _ => True
  | .gate _ q a => 0 ≤ q ∧ q ≤ p ∧ nested q a
  | .fork a b => nested p a ∧ nested p b

def bill : Tree V → ℚ
  | .nil | .leaf _ => 0
  | .gate E q a => q*E.card + bill a
  | .fork a b => bill a + bill b

def load (g : Label V) (p : ℚ) : Tree V → ℚ
  | .nil => 0
  | .leaf u => if g = u then p else 0
  | .gate _ q a => load g q a
  | .fork a b => min p (load g p a + load g p b)

def funds (t : Tree V) (Q : Graph V) :=
  ∑ p ∈ Q, min (load (false,p.1) 1 t) (load (true,p.2) 1 t)

def put (b : ℚ) : Tree V → Tree V
  | .nil => .nil
  | .leaf g => .leaf g
  | .gate E q a => .gate E (b*q) (put b a)
  | .fork a c => .fork (put b a) (put b c)

def conditional (p : ℚ) : Tree V → Tree V
  | .nil => .nil
  | .leaf u => .leaf u
  | .gate E q a => .gate E (if p = 0 then 0 else q/p) (conditional q a)
  | .fork a b => .fork (conditional p a) (conditional p b)

def shape : Tree V → Tree V
  | .nil => .nil
  | .leaf u => .leaf u
  | .gate E _ a => .gate E 1 (shape a)
  | .fork a b => .fork (shape a) (shape b)

omit [LinearOrder V] in
theorem conditional_ok (ok : nested 1 t) (v : Valid h (shape t)) :
    Valid h (conditional 1 t) ∧ cost (conditional 1 t) = bill t ∧
    size (conditional 1 t) = size (shape t) := by
  have step (t : Tree V) (h : ℕ) (p : ℚ) (l : 0 ≤ p) (a : nested p t)
      (m : Valid h (shape t)) : Valid h (conditional p t) ∧ p*cost (conditional p t) = bill t ∧
        size (conditional p t) = size (shape t) := by
    induction t generalizing h p with
    | nil | leaf => exact ⟨trivial,by simp [conditional,cost,bill],rfl⟩
    | fork x y ix iy =>
      obtain ⟨ex,bx,sx⟩ := ix h p l a.1 m.1
      obtain ⟨ey,by',sy⟩ := iy h p l a.2 m.2
      exact ⟨⟨ex,ey⟩,by rw [conditional,cost,bill,mul_add,bx,by'],
        by rw [conditional,shape,size,size,sx,sy]⟩
    | gate E q x ih =>
      cases h with
      | zero => exact (show False from m).elim
      | succ h =>
        obtain ⟨u,w,z⟩ := a
        obtain ⟨e,b,s⟩ := ih h q u z m.2.2
        have id : p*(if p = 0 then 0 else q/p) = q := by
          split
          next eq => rw [eq,zero_mul];linarith
          next ne => field_simp
        refine ⟨⟨?_,?_,e⟩,?_,by rw [conditional,shape,size,size,s]⟩
        · split <;> positivity
        · split
          · norm_num
          next ne => exact (div_le_iff₀ (lt_of_le_of_ne l (Ne.symm ne))).mpr (by simpa)
        rw [conditional,cost,bill,← mul_assoc,id,mul_add,b]
  simpa using step t h 1 zero_le_one ok v

theorem conditional_mass {p : ℚ} (nonneg : 0 ≤ p) (ok : nested p t) (g : Label V) :
    p*mass g (conditional p t) = load g p t := by
  induction t generalizing p with
  | nil => simp [conditional,load,mass]
  | leaf u => by_cases m : g = u <;> simp [conditional,load,mass,m]
  | gate E q a ih =>
    obtain ⟨l,u,b⟩ := ok
    rw [conditional,mass,load,← ih l b,← mul_assoc]
    congr 1
    split
    next e => rw [e,zero_mul]; linarith
    next ne => field_simp
  | fork a b ia ib =>
    rw [conditional,mass,load,← ia nonneg ok.1,← ib nonneg ok.2,← mul_add]
    rw [mul_min_of_nonneg _ _ nonneg,mul_one]

theorem funds_eq (ok : nested 1 t) : total (conditional 1 t) Q = funds t Q := by
  apply sum_congr rfl
  intro p _
  rw [strength,← conditional_mass zero_le_one ok,← conditional_mass zero_le_one ok,one_mul,one_mul]

omit [LinearOrder V] in
theorem scaled {b : ℚ} (u : 0 ≤ b) (l : b ≤ 1) (ok : nested 1 t) :
    shape (put b t) = shape t ∧ bill (put b t) = b*bill t ∧ nested 1 (put b t) := by
  have step (t : Tree V) (p : ℚ) (a : nested p t) : shape (put b t) = shape t ∧
      bill (put b t) = b*bill t ∧ ∀ z ≥ b*p, nested z (put b t) := by
    induction t generalizing p with
    | nil | leaf => exact ⟨rfl,by simp [bill,put],fun _ _ => trivial⟩
    | fork x y ix iy =>
      obtain ⟨e,f,w⟩ := ix p a.1
      obtain ⟨m,n,v⟩ := iy p a.2
      exact ⟨by rw [put,shape,shape,e,m],by rw [put,bill,bill,f,n,mul_add],
        fun z h => ⟨w z h,v z h⟩⟩
    | gate E q x ih =>
      obtain ⟨m,n,w⟩ := a
      obtain ⟨c,f,y⟩ := ih q w
      exact ⟨by rw [put,shape,shape,c],by rw [put,bill,bill,f]; ring,
        fun z h => ⟨mul_nonneg u m,(mul_le_mul_of_nonneg_left n u).trans h,y _ le_rfl⟩⟩
  obtain ⟨m,n,y⟩ := step t 1 ok
  exact ⟨m,n,y _ (by simpa)⟩

theorem loads_scaled {b : ℚ} (u : 0 ≤ b) (g : Label V) (t : Tree V) (p z : ℚ) (m : b*p ≤ z) :
    b*load g p t ≤ load g z (put b t) := by
  induction t generalizing p z with
  | nil => simp [load,put]
  | leaf v => by_cases h : g = v <;> simp [h,load,put,m]
  | gate E q a ih => exact ih q _ le_rfl
  | fork a c ia ic =>
    rw [load,put,load]
    refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) u).trans m) ?_
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) u).trans
    rw [mul_add]
    exact add_le_add (ia p z m) (ic p z m)

theorem funds_scaled {b : ℚ} (u : 0 ≤ b) (l : b ≤ 1) : b*funds t Q ≤ funds (put b t) Q := by
  rw [funds,mul_sum]
  apply sum_le_sum
  intro p _
  have a := loads_scaled u (false,p.1) t 1 1 (by simpa)
  have c := loads_scaled u (true,p.2) t 1 1 (by simpa)
  exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) u).trans a)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) u).trans c)

def Feasible (pattern t : Tree V) (Q : Graph V) :=
  shape t = pattern ∧ nested 1 t ∧ 1 ≤ funds t Q

def Optimal (pattern t : Tree V) (Q : Graph V) :=
  Feasible pattern t Q ∧ ∀ u, Feasible pattern u Q → bill t ≤ bill u

theorem compare {u pattern : Tree V} {m : ℕ} (opt : Optimal pattern t Q)
    (e : shape u = pattern) (n : nested 1 u) (pos : 0 < m) (covers : (m:ℚ) ≤ funds u Q) :
    bill t * m ≤ bill u := by
  have p : 0 < (m:ℚ) := Nat.cast_pos.mpr pos
  have l : 1/(m:ℚ) ≤ 1 := (div_le_iff₀ p).mpr (by rw [one_mul];exact_mod_cast pos)
  have q : 0 ≤ 1/(m:ℚ) := by positivity
  obtain ⟨a,b,c⟩ := scaled q l n
  have f : Feasible pattern (put (1/m) u) Q := by
    refine ⟨a.trans e,c,le_trans ?_ (funds_scaled q l)⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left covers q)
    exact le_of_eq (by field_simp)
  have z := opt.2 _ f
  rw [b,one_div,inv_mul_eq_div] at z
  exact (le_div_iff₀ p).mp z

theorem sound_conditional {A : Graph V} (s : Sound G r A (shape t)) (b : ℚ) :
    Sound G r A (conditional b t) := by
  induction t generalizing A b with
  | nil | leaf => exact s
  | gate E q a ih => exact ⟨s.1,ih s.2 _⟩
  | fork a z ia iz => exact ⟨ia s.1 _,iz s.2 _⟩

theorem no_free {A : Graph V} (ok : Valid h t) (s : Sound G r A t)
    (z : cost t = 0) (g : Label V) (l : 0 < mass g t) : links A r g := by
  induction t generalizing A h with
  | nil => simp [mass] at l
  | leaf v =>
    by_cases e : g = v
    · rw [e]; exact s
    simp [mass,e] at l
  | gate E q a ih =>
    cases h with
    | zero => exact (show False from ok).elim
    | succ h =>
      obtain ⟨p,_,m⟩ := ok
      have w : q ≠ 0 := by intro e; simp [mass,e] at l
      rw [cost] at z
      have e := (mul_eq_zero.mp z).resolve_left w
      have ce := cost_pos m
      have pe : (0:ℚ) ≤ E.card := Nat.cast_nonneg _
      have empty : E = ∅ := card_eq_zero.mp (by exact_mod_cast (show (E.card:ℚ) = 0 by linarith))
      have a := s.2
      rw [empty,union_empty] at a
      rw [mass] at l
      exact ih m a (by linarith) (pos_of_mul_pos_right l p)
  | fork a b ia ib =>
    have za := cost_pos ok.1
    have zb := cost_pos ok.2
    rw [cost] at z
    have p := (lt_min_iff.mp (show 0 < min 1 (mass g a+mass g b) from l)).2
    by_cases e : 0 < mass g a
    · exact ia ok.1 s.1 (by linarith) e
    exact ib ok.2 s.2 (by linarith) (by linarith)

theorem paid (ok : Valid h t) (s : Sound G r ∅ t) (norm : 1 ≤ total t Q)
    (live : ∀ p ∈ Q, p.1 ≠ p.2) : 0 < cost t := by
  by_contra! z
  have eq := le_antisymm z (cost_pos ok)
  have ne : ∃ p ∈ Q, 0 < strength t p := by
    by_contra! b
    have u : total t Q ≤ 0 := sum_nonpos b
    linarith
  obtain ⟨p,m,a⟩ := ne
  obtain ⟨l,u⟩ := lt_min_iff.mp a
  have x : Reach (∅ : Graph V) p.1 r := no_free ok s eq (false,p.1) l
  have y : Reach (∅ : Graph V) r p.2 := no_free ok s eq (true,p.2) u
  rcases (x.trans y).cases_head with e|⟨_,b,_⟩
  · exact live p m e
  exact notMem_empty _ b
end ReachabilityPreservers.MDGC
