import OptimalInner.Collapse

namespace OptimalInner.Clique
open Outer Pipe

variable {a r : ℤ} {ψ : ℕ} {d : Label} {x y : End} {s : Finset Key}

def out (e : Arc) : End := (e.1,true,e.2)
def into (e : Arc) : End := (advance e.1 e.2,false,e.2)

noncomputable def bundle (a r : ℤ) (hp : 0 < ψ) : Bundle End :=
  ⟨arcs a r (dirs r),out,into,ψ,hp⟩

def Used (a r : ℤ) (k : Key) :=
  ∃ d ∈ family a r (dirs r), k ∈ demand a r d

def Fee (a r : ℤ) (x y : End) (k : Key) :=
  Used a r k ∧
    ((x = (k.1,false,k.2.1) ∧ y = (k.1,true,k.2.2)) ∨
     (y = (k.1,false,k.2.1) ∧ x = (k.1,true,k.2.2)))

def Inside (a r : ℤ) (s : Finset Key) (x y : End) := ∃ k ∈ s, Fee a r x y k

def Adj (a r : ℤ) (hp : 0 < ψ) := (bundle a r hp).Edge (fun x y => ∃ k, Fee a r x y k)

def start (d : Label) : End := out (arc d 0)
noncomputable def stop (a r : ℤ) (d : Label) : End := into (arc d (steps a r d - 1))

theorem fee_symm {k : Key} (h : Fee a r x y k) : Fee a r y x k := ⟨h.1,h.2.symm⟩

theorem fee_copy (a r : ℤ) (x y : End) (k : Key) (h : Fee a r x y k) :
    x.1 = y.1 := by rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem turns (hd : d ∈ family a r (dirs r)) {i : ℕ} (hi : i+1 < steps a r d) :
    Fee a r (into (arc d i)) (out (arc d (i+1))) (turn d i) :=
  ⟨⟨d,hd,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩

theorem projection (a r : ℤ) (hp : 0 < ψ) :
    Over (bundle a r hp) Prod.fst a r (dirs r) := by
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,single_of_ports ?_ ?_ ?_⟩
  · rintro ⟨p,w⟩ _ ⟨q,v⟩ _ e
    simpa [bundle,out] using e
  · rintro ⟨p,w⟩ _ ⟨q,v⟩ _ e
    change into (p,w) = into (q,v) at e
    simp only [into,Prod.mk.injEq] at e
    obtain ⟨e,-,rfl⟩ := e
    have ep : p = q := by
      apply track_injective w w 1
      change follow w w p = follow w w q
      simpa only [follow,coord,ite_self] using e
    rw [ep]
  · intro e _ f _
    simp [bundle,out,into]

theorem ends (hr : 0 < r) (ha : 8*r ≤ a) (hd : d ∈ family a r (dirs r)) :
    (start d).1 = d.1 ∧ (stop a r d).1 = atV d (steps a r d) := by
  have eq := (claim_5_2 hr ha (valid_dirs r) hd).1
  refine ⟨rfl,?_⟩
  change atV d (steps a r d - 1 + 1) = _
  rw [show steps a r d-1+1 = steps a r d by omega]

theorem lift_path (hp : 0 < ψ) (hr : 0 < r) (ha : 8*r ≤ a)
    (hd : d ∈ family a r (dirs r)) :
    Travel (Adj a r hp) (.inl (start d)) (.inl (stop a r d))
      (ψ*steps a r d + (demand a r d).card) := by
  have each (i : ℕ) (hi : i < steps a r d) :
      Travel (Adj a r hp) (.inl (start d)) (.inl (into (arc d i))) (ψ*(i+1)+i) := by
    have pipe : Travel (Adj a r hp) (.inl (out (arc d i))) (.inl (into (arc d i))) ψ :=
      (bundle a r hp).traverse _ (arc_iff.mpr ⟨d,hd,i,hi,rfl⟩)
    induction i with
    | zero => simpa [start] using pipe
    | succ i ih =>
      have prev := ih (by omega) ((bundle a r hp).traverse _
        (arc_iff.mpr ⟨d,hd,i,by omega,rfl⟩))
      have inner : Adj a r hp (.inl (into (arc d i))) (.inl (out (arc d (i+1)))) :=
        Or.inr ⟨_,_,rfl,rfl,_,turns hd hi⟩
      rw [show ψ*(i+1+1)+(i+1) = ψ*(i+1)+i+(ψ+1) by ring]
      exact Travel.join prev (Travel.prepend inner pipe)
  have eq := (claim_5_2 hr ha (valid_dirs r) hd).1
  have t := each (steps a r d-1) (by omega)
  rw [show steps a r d-1+1 = steps a r d by omega,
      show steps a r d-1 = (demand a r d).card by omega] at t
  unfold stop
  rw [show steps a r d-1 = (demand a r d).card by omega]
  exact t

end OptimalInner.Clique

namespace OptimalInner.Clique
open Outer Pipe

variable {a r : ℤ} {ψ : ℕ} {d : Label} {s : Finset Key} {hp : 0 < ψ}

theorem same (a r : ℤ) (s : Finset Key) (u v : End)
    (e : Inside a r s u v) : u.1 = v.1 := by
  obtain ⟨k,-,e⟩ := e
  exact fee_copy a r u v k e

theorem assigned {m l n : ℕ}
    (hr : 0 < r) (ha : 8*r ≤ a) (hd : d ∈ family a r (dirs r))
    (c : Sections (bundle a r hp) (Inside a r s) (start d) (stop a r d) m l n)
    {i : ℕ} (hi : i < m) (bound : i < steps a r d)
    (e : (c.enter i).1 = atV d i) (e' : (c.enter (i+1)).1 = atV d (i+1)) :
    c.leave i = out (arc d i) ∧ c.enter (i+1) = into (arc d i) := by
  have eq := Over.flat (same a r s) (c.inner i hi.le)
  exact (projection a r hp).recover hr ha (valid_dirs r) (c.cross i hi)
    (e := arc d i) (arc_iff.mpr ⟨d,hd,i,bound,rfl⟩) (eq.symm.trans e) e'

theorem one {u v : End} (w : Travel (Inside a r s) u v 1) : Inside a r s u v := by
  obtain ⟨π,rfl,rfl,run⟩ := w
  exact run 0 (by decide)

theorem required {i : ℕ} (h : Inside a r s (into (arc d i)) (out (arc d (i+1)))) :
    turn d i ∈ s := by
  obtain ⟨⟨p,x,y⟩,hk,-,e⟩ := h
  rcases e with ⟨e,f⟩ | ⟨e,f⟩
  · have h₁ : atV d (i+1) = p := (Prod.mk.inj e).1
    have h₂ : (arc d i).2 = x := (Prod.mk.inj (Prod.mk.inj e).2).2
    have h₃ : (arc d (i+1)).2 = y := (Prod.mk.inj (Prod.mk.inj f).2).2
    rwa [turn,h₁,h₂,h₃]
  · simp [out] at e

theorem contraction_detour {len : ℕ}
    (hr : 0 < r) (ha : 8*r ≤ a) (hd : d ∈ family a r (dirs r))
    (w : Travel ((bundle a r hp).Edge (Inside a r s)) (.inl (start d))
      (.inl (stop a r d)) len) :
    ψ*(steps a r d + 1) + steps a r d ≤ len ∨
    ψ*steps a r d + (demand a r d).card + (demand a r d \ s).card ≤ len := by
  have g := projection a r hp
  have sym : ∀ x y, Inside a r s x y → Inside a r s y x := by
    rintro x y ⟨k,h,e⟩
    exact ⟨k,h,fee_symm e⟩
  obtain ⟨m,l,n,le,plan⟩ := Pipe.reduce g.unique sym w
  obtain ⟨c⟩ := pack plan
  obtain ⟨walk,es,et⟩ := g.projected (same a r s) c
  have p : Projection a r (dirs r) d (fun i => (c.enter i).1) m :=
    ⟨walk,es.trans (ends hr ha hd).1,et.trans (ends hr ha hd).2⟩
  by_cases short : m ≤ steps a r d
  · apply detour hr ha (valid_dirs r) hd p (fun i => c.price (i+1)) ((internal_cost c).trans le)
    · exact fun i hi => c.positive (i+1) (by omega) hi
    · intro i hi e e' e'' cost
      have h₁ := (assigned hr ha hd c (i := i) (by omega) (by omega) e e').2
      have h₂ := (assigned hr ha hd c (i := i+1) hi (by omega) e' e'').1
      have inner := c.inner (i+1) hi.le
      change c.price (i+1) = 1 at cost
      rw [h₁,h₂,cost] at inner
      exact required (one inner)
  · left
    have base := (internal_cost c).trans le
    have sum : m-1 ≤ ∑ i ∈ Finset.range (m-1), c.price (i+1) := by
      calc
        _ = ∑ _i ∈ Finset.range (m-1), (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => c.positive _ (by omega)
          (by have := Finset.mem_range.mp hi; omega)
    exact (Nat.add_le_add (Nat.mul_le_mul_left ψ (show steps a r d+1 ≤ m by omega))
      ((show steps a r d ≤ m-1 by omega).trans sum)).trans base

theorem contraction_budget {len : ℕ}
    (hr : 0 < r) (ha : 8*r ≤ a) (hd : d ∈ family a r (dirs r))
    (w : Log (bundle a r hp) (Fee a r) (.inl (start d)) (.inl (stop a r d)) len s) :
    ψ*steps a r d + s.card ≤ len := by
  obtain ⟨m,⟨π,es,et,walk⟩,le⟩ := (projection a r hp).discounted (fee_copy a r) w
  exact project (realize hr ha (valid_dirs r)) hd
    (π := π) (n := m) ⟨walk,es.trans (ends hr ha hd).1,et.trans (ends hr ha hd).2⟩ le

end OptimalInner.Clique
