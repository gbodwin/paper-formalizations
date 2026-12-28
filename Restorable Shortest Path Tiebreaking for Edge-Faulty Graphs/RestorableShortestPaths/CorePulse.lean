import RestorableShortestPaths.CoreWindowSuccess

/-!
# Finding a common diameter bound with no initial estimate

All processors know their addresses in Fin n and the same positive n.
In trial i, address zero floods for R=2^i rounds. Then all untouched
vertices flood for 2R+1 rounds. If anything was missed, some untouched
vertex is adjacent to the ball, hence every reached processor sees the
negative reply. Every trial terminates with a unanimous decision.
-/

namespace RestorableShortestPaths.Distributed.Discovery

open Local

variable {n i D : Nat} {G : Graph (Fin n)} {P : Neighbors n} {x y o : Fin n}

def Connected (G : Graph (Fin n)) : Prop := ∀ x y, Reach G x y

def pulse (P : Neighbors n) (start : Fin n → Bool) : Nat → Fin n → Bool
  | 0 => start
  | i+1 => fun x => pulse P start i x || (P x).any (pulse P start i)

theorem pulse_iff (h : Input G P) (start : Fin n → Bool) :
    pulse P start i x = true ↔
    ∃ y p, Walk G x y p ∧ p.length ≤ i ∧ start y = true := by
  induction i generalizing x with
  | zero =>
    constructor
    · exact fun hs => ⟨_,_,.nil _,by simp,hs⟩
    · rintro ⟨y,p,hp,hl,hs⟩
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      obtain rfl := hp.nil_eq
      exact hs
  | succ i ih =>
    rw [pulse,Bool.or_eq_true,List.any_eq_true]
    constructor
    · rintro (hs | ⟨z,hz,hs⟩)
      · obtain ⟨y,p,hp,hl,he⟩ := ih.mp hs
        exact ⟨_,_,hp,by omega,he⟩
      · obtain ⟨y,p,hp,hl,he⟩ := ih.mp hs
        exact ⟨_,_,.cons ((h x z).mp hz) hp,by simp [hl],he⟩
    · rintro ⟨y,p,hp,hl,he⟩
      cases hp with
      | nil => exact Or.inl (ih.mpr ⟨_,_,.nil _,by simp,he⟩)
      | cons ha hw =>
        exact Or.inr ⟨_,(h _ _).mpr ha,ih.mpr ⟨_,_,hw,by simpa using hl,he⟩⟩

def arrived (P : Neighbors n) (o : Fin n) (R : Nat) : Fin n → Bool :=
  pulse P (fun y => decide (y = o)) R

theorem arrived_iff (h : Input G P) {R : Nat} :
    arrived P o R x = true ↔ ∃ p, Walk G x o p ∧ p.length ≤ R := by
  rw [arrived,pulse_iff h]
  constructor
  · rintro ⟨y,p,hp,hl,hs⟩
    obtain rfl := of_decide_eq_true hs
    exact ⟨_,hp,hl⟩
  · rintro ⟨p,hp,hl⟩
    exact ⟨_,_,hp,hl,decide_eq_true rfl⟩

def accept (P : Neighbors n) (o : Fin n) (R : Nat) (x : Fin n) : Bool :=
  !pulse P (fun y => !arrived P o R y) (2*R+1) x

def Within (G : Graph (Fin n)) (o : Fin n) (R : Nat) : Prop :=
  ∀ y, ∃ p, Walk G y o p ∧ p.length ≤ R

theorem accept_iff (h : Input G P) (hc : Connected G) (R : Nat) :
    accept P o R x = true ↔ Within G o R := by
  simp only [accept,Bool.not_eq_true',← Bool.not_eq_true,pulse_iff h]
  constructor
  · intro hn y
    by_contra hy
    apply hn
    by_cases hx : arrived P o R x = true
    · obtain ⟨p,hp,hpl⟩ := (arrived_iff h).mp hx
      obtain ⟨q,hq⟩ := hc o y
      have ho := (arrived_iff h (o := o) (x := o) (R := R)).mpr ⟨_,.nil _,by simp⟩
      obtain ⟨z,t,_,_,_,_,ha,_,hz,ht⟩ := hq.crossing
        (fun z => arrived P o R z = true) ho (fun he => hy ((arrived_iff h).mp he))
      obtain ⟨r,hr,hrl⟩ := (arrived_iff h).mp hz
      exact ⟨_,_,(hp.append hr.reverse).append (.single ha),
        by simp only [List.length_append,rev_length,List.length_cons,List.length_nil];omega,ht⟩
    · exact ⟨_,_,.nil _,by simp,hx⟩
  · rintro hall ⟨y,_,_,_,hy⟩
    exact hy ((arrived_iff h).mpr (hall y))

theorem Within.diameter {R : Nat} (h : Within G o R) : Diameter G (2*R) := by
  intro x y _
  obtain ⟨p,hp,hpl⟩ := h x
  obtain ⟨q,hq,hql⟩ := h y
  exact ⟨_,hp.append hq.reverse,by rw [List.length_append,rev_length];omega⟩

end RestorableShortestPaths.Distributed.Discovery
