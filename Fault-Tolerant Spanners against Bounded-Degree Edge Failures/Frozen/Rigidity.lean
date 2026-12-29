prelude
import PortCut

namespace Moving
open JointCover Fabric Host Transfer Traces Ports SparseHost
variable {E V : Type} {N d C H s L ell B k : Nat}

/-- The graph is on the support of R, represented inside a possibly larger type.
The active vertices have degree in [d,6d]. -/
structure Simple (R : V → V → Prop) (N d : Nat) : Prop where
  sym : ∀ x y, R x y → R y x
  irr : ∀ x, ¬R x x
  order : ∃ vs : List V, vs.length ≤ N ∧ ∀ x y, R x y → x ∈ vs
  low : ∀ x y, R x y → ∃ ns : List V, ns.Nodup ∧ d ≤ ns.length ∧ ∀ z ∈ ns, R x z
  high : ∀ x, ∃ ns : List V, ns.length ≤ 6*d ∧ ∀ y, R x y → y ∈ ns

structure Matching (R M : V → V → Prop) : Prop where
  sym : ∀ x y, M x y → M y x
  sub : ∀ x y, M x y → R x y
  unique : ∀ x y z, M x y → M x z → y = z

def Survives (R M : V → V → Prop) (L : Nat) (x y : V) :=
  Near (fun a b => R a b ∧ ¬M a b) (fun _ => 0) L (x,y)

/-- No port structure or routing premise. Only one-hop moving-cut expansion
and matching faults on nearly regular finite simple graphs are required. -/
def Rigid (N d s K ell : Nat) : Prop :=
  ∀ (V : Type) [DecidableEq V] (R M : V → V → Prop),
    Simple R N d → DegreeLC R 1 s K → Matching R M →
    ∀ x y, M x y → Survives R M ell x y

variable [DecidableEq E] {F : List E} {gs : List (Gap E)} {p : Code E}
    {v w z : Node E}

def Fault (F : List E) (x y : Node E) :=
  ∃ t : Pin E, t.1 ∈ F ∧ x = .inl t ∧ y = .inl (opp t)

theorem matched (gs : List (Gap E)) (F : List E) :
    Matching (Adj gs F) (Fault F) := by
  constructor
  · rintro _ _ ⟨t,ht,rfl,rfl⟩
    exact ⟨opp t,ht,rfl,by simp [opp]⟩
  · rintro _ _ ⟨t,ht,rfl,rfl⟩
    refine ⟨?_,.inr ⟨t,ht,rfl,rfl⟩⟩
    obtain ⟨e,i⟩ := t
    cases i <;> simp [opp]
  · rintro _ _ _ ⟨t,_,rfl,rfl⟩ ⟨u,_,he,rfl⟩
    rw [Sum.inl.inj he]

theorem simple_host (r : Regular F gs N d (6*d)) : Simple (Adj gs F) N d := by
  have active {v w} (h : Adj gs F v w) : On gs F v := by
    rcases h.2 with ⟨t,ht,hv,_⟩|⟨t,ht,rfl,_⟩
    · exact ⟨t,ht,hv⟩
    · exact ⟨t,ht,mem_center.mpr rfl⟩
  obtain ⟨vs,hv,hs⟩ := r.1
  exact ⟨symmetry,fun _ h => h.1 rfl,⟨vs,hv,fun _ _ h => hs _ (active h)⟩,
    fun _ _ h => r.2.1 _ (active h),r.2.2⟩

theorem extend_safe {i j : Nat} (h : Safe gs F v w i) (r : Safe gs F w z j) :
    Safe gs F v z (i+j) := by
  induction h with
  | stop => simpa
  | step a _ ih =>
    rw [Nat.succ_add]
    exact .step a (ih r)

theorem reverse_safe (h : Safe gs F v w k) : Safe gs F w v k := by
  induction h with
  | stop => exact .stop
  | step a _ ih =>
    obtain ⟨t,ht,h1,h2⟩ := a
    exact extend_safe ih (.step ⟨t,ht,h2,h1⟩ .stop)

theorem after (h : Survives (Adj gs F) (Fault F) ell v w) :
    ∃ i ≤ ell, Safe gs F v w i := by
  obtain ⟨l,ht,hs,hl⟩ := h
  have aux {a b : Node E} {l : List (Arc E)} (ht : Trail id a b l)
      (hs : ∀ e ∈ l, ValidArc (fun a b => Adj gs F a b ∧ ¬Fault F a b) e) :
      ∃ i ≤ l.length, Safe gs F a b i := by
    induction ht with
    | stay => exact ⟨0,by simp,.stop⟩
    | step e =>
      rcases hs e (by simp) with he|⟨ha,hf⟩
      · exact ⟨0,by simp,by change Safe gs F e.1 e.2 0; rw [he]; exact .stop⟩
      · exact ⟨1,by simp,.step (ha.2.resolve_right hf) .stop⟩
    | flip _ ih =>
      obtain ⟨i,hi,h⟩ := ih hs
      exact ⟨i,hi,reverse_safe h⟩
    | join _ _ ih ij =>
      obtain ⟨i,hi,h⟩ := ih (fun _ h => hs _ (List.mem_append_left _ h))
      obtain ⟨j,hj,r⟩ := ij (fun _ h => hs _ (List.mem_append_right _ h))
      exact ⟨i+j,by rw [List.length_append]; omega,extend_safe h r⟩
  obtain ⟨i,hi,h⟩ := aux ht hs
  exact ⟨i,by omega,h⟩

theorem host_lc (hs : 6*L+4 ≤ s) (hn : F.Nodup) (h : Valid F d L C p) (hc : C < d)
    (r : Regular F (graph F d p) N d (6*d)) :
    DegreeLC (Adj (graph F d p) F) 1 s (144+24*C) := by
  rw [show 144+24*C = 4*(24+(2+C)*6) by omega]
  refine port_expansion (by omega : 2*(3*L+2) ≤ s) r ?_ (by omega) (by omega) (one_hop (by omega) hn h)
  intro e
  obtain ⟨ns,hb,hs⟩ := center_cap hn h hc e
  exact ⟨ns,by omega,hs⟩

theorem lc_reduce {M : Nat} (hc : C < d)
    (hr : Rigid (M*2 + M*d*(L+1)) d (6*L+4) (144+24*C) ell) :
    MatchingRepair E M d L C ell := by
  intro F hn _ p hp reg e he
  have reg' : Regular F (graph F d p) (M*2 + M*d*(L+1)) d (6*d) := by
    refine ⟨reg.1,reg.2.1,?_⟩
    intro v
    obtain ⟨ns,hb,hs⟩ := reg.2.2 v
    exact ⟨ns,by omega,hs⟩
  exact after (hr _ _ _ (simple_host reg') (host_lc (Nat.le_refl _) hn hp hc reg') (matched _ F) _ _
    ⟨(e,false),he,rfl,rfl⟩)

theorem lc_spanner [DecidableEq V] {vs : List V} {f m u : Nat}
    (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u))
    (hf : 0 < f) (hpos : 1 ≤ ell)
    (hr : let n := vs.length
          let c := outC n f m u
          let D := outL u
          Rigid (n*n*2 + n*n*(m*c)*(D+1)) (m*c) (6*D+4) (144+24*c) ell) :
    ∃ H, H.length ≤ sparsity vs.length f m u ∧
      FaultSpanner phys input H f (outL u*(ell*outL u)) := by
  have hc := (positive (n := vs.length) (m := m) (f := f) hu).1
  have hmc : outC vs.length f m u < m*outC vs.length f m u := by
    simpa using Nat.mul_lt_mul_of_pos_right hm hc
  exact matching_transfer phys input hv hn inj loopless hm hu hs hf hpos (lc_reduce hmc hr)
end Moving

namespace Tree
open Moving JointCover Fabric Host Transfer Traces Ports
variable {B d k ell : Nat}

/-- Actual moving-cut expansion for all scaled directed integer vertex demands.
The conclusion is independent of the port and word representations. -/
theorem moving_witness (k : Nat) (h : B+3 ≤ d) {s : Nat} (hs : 6*B+4 ≤ s) :
    ∃ (V : Type) (_ : DecidableEq V) (R M : V → V → Prop) (x y : V),
      Simple R (d^(2*(k+1))) d ∧ DegreeLC R 1 s 168 ∧
      Matching R M ∧ M x y ∧ ∀ l, Survives R M l x y → B^k ≤ l := by
  let F := tree d B k
  let gs := graph F d (words B k)
  have hp := certify d B k
  have hn := unique d B k
  have reg : Regular F gs (d^(2*(k+1))) d (6*d) := by
    refine ⟨?_,fun _ => at_least hn hp,?_⟩
    · obtain ⟨ns,hl,hs⟩ := cover_size hp
      have hb := tree_size d B k
      have hc := Nat.add_le_add (Nat.mul_le_mul_right 2 hb)
        (Nat.mul_le_mul_right (B+1) (Nat.mul_le_mul_right d hb))
      exact ⟨ns,Nat.le_trans hl (Nat.le_trans hc (polynomial h k)),hs⟩
    · intro v
      obtain ⟨ns,hl,hs⟩ := at_most hn hp v
      exact ⟨ns,by omega,hs⟩
  refine ⟨Node Addr,inferInstance,Adj gs F,Fault F,.inl ([],false),.inl ([],true),
    simple_host reg,host_lc hs hn hp (by omega) reg,matched gs F,⟨([],false),root d B k,rfl,rfl⟩,?_⟩
  intro l hl
  obtain ⟨i,hi,hs⟩ := after hl
  obtain ⟨w,hw,hb,hsub⟩ := project_safe hs (mem_center.mpr rfl)
  have hh := (lipschitz (d := d) (B := B) (k := k) hw (fun _ h => hsub _ h)).2
  exact Nat.le_trans (by simpa [position,base] using hh) (Nat.le_trans hb hi)

theorem lc_lower (h : B+3 ≤ d) {s : Nat} (hs : 6*B+4 ≤ s)
    (r : Rigid (d^(2*(k+1))) d s 168 ell) : B^k ≤ ell := by
  obtain ⟨V,dec,R,M,x,y,hs,hc,hm,hxy,hl⟩ := moving_witness k h hs
  exact hl _ (@r V dec R M hs hc hm x y hxy)
end Tree
