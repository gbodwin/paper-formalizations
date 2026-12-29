import ReachabilityPreservers.RationalFlow
namespace ReachabilityPreservers.Network
open Finset FM Cert
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {x : Table V}

def account (G : Graph V) (d : ℕ) (z : Dual V) (x : Table V) (p : Edge V) :=
  (2*z.reward - z.penalty p)*x (.val p) +
  (∑ e ∈ arcs G, z.price p e * budget G d (p,e) x) +
  ∑ i ∈ range (d+1), ∑ u, z.pot p i u * balance G d (p,i,u) x

structure Weights (G : Graph V) (z : Dual V) : Prop where
  reward : 0 ≤ z.reward
  penalties : ∀ p, 0 ≤ z.penalty p
  costs : ∀ p e, 0 ≤ z.price p e
  outside : ∀ p e, e ∉ arcs G → z.price p e = 0

theorem extract {m : ℚ} {f : Expr (Var V)} (h : Mix (rows G Q d) m f) :
    ∃ z, Weights G z ∧ ∀ x, f x = -z.amount Q + ∑ p ∈ Q, account G d z x p := by
  unfold rows at h
  obtain ⟨a,_,t,B,u,v,_,e⟩ := h.split
  obtain ⟨_,_,w,C,l,r,_,y⟩ := v.split
  obtain ⟨_,_,g,H,k,n,_,o⟩ := r.split
  obtain ⟨_,_,i,j,s,b,_,z⟩ := n.split
  obtain ⟨pen,pp,ep⟩ := l.indexed
  obtain ⟨price,cp,ec⟩ := k.indexed
  obtain ⟨left,_,el⟩ := s.indexed
  obtain ⟨right,_,er⟩ := b.indexed
  let D : Dual V := ⟨a,pen,fun p e => if e ∈ arcs G then price (p,e) else 0,
    fun p i v => left (p,i,v)-right (p,i,v)⟩
  refine ⟨D,⟨u.nn,pp,?_,?_⟩,?_⟩
  · intro p e; change 0 ≤ if e ∈ arcs G then _ else _;split
    · exact cp _
    exact le_rfl
  · intro p e ne; simp [D,ne]
  intro x
  have q : H x = ∑ p ∈ Q, ∑ i ∈ range (d+1), ∑ u,
      D.pot p i u * balance G d (p,i,u) x := by
    rw [z,el,er,← sum_add_distrib,nodes,sum_product]
    apply sum_congr rfl
    intro p _
    rw [sum_product]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro v _
    simp only [D]
    ring
  have price_eq : g x = ∑ p ∈ Q, ∑ e ∈ arcs G, D.price p e * budget G d (p,e) x := by
    rw [ec,sum_product]
    exact sum_congr rfl fun p _ => sum_congr rfl fun e m => by simp [D,m]
  rw [e,y,o,q,price_eq,ep,u.single]
  simp only [account,Dual.amount,total,upper,sum_add_distrib,sub_mul,mul_sub,sum_sub_distrib,
    mul_one,← mul_sum]
  simp only [D]
  ring

theorem optimal_price (yes : ∃ y, Valid G Q d y) :
    ∃ x z, Valid G Q d x ∧ Weights G z ∧ ∀ y, Sat (domain G Q d) y →
      objective G x + (-z.amount Q + ∑ p ∈ Q, account G d z y p) ≤ objective G y := by
  have a : ∀ f ∈ domain G Q d, Aff f := by
    simp only [domain,forall_mem_image]
    exact fun i _ => coord i
  have b : Aff (objective G) := sigma G (fun e (x : Table V) => x (.cap e)) (fun _ _ => coord _)
  obtain ⟨x,_,f,m,l,k,w⟩ := minimize a (rows_aff G Q d) b
    (by simpa only [← valid_iff]) (fun y h =>
      sum_nonneg fun _ u => domain_iff.mp h _ (cap_mem Q d u))
  obtain ⟨z,j,v⟩ := extract k
  exact ⟨x,z,valid_iff.mpr ⟨m,l⟩,j,fun y e => by rw [← v y];exact w y e⟩

theorem collect (G : Graph V) (d : ℕ) (z : Dual V) (x : Table V) (p : Edge V) :
    (∑ i ∈ range (d+1), ∑ u, z.pot p i u * balance G d (p,i,u) x) =
    (z.pot p 0 p.1-z.pot p d p.2)*x (.val p) +
      ∑ i ∈ range d, ∑ e : Edge V, (z.pot p (i+1) e.2-z.pot p i e.1)*flow G x p i e := by
  let R := fun i => ∑ u, z.pot p i u * incoming G x p i u
  let S := fun i => ∑ u, z.pot p i u * outgoing G d x p i u
  have one : R 0 = z.pot p 0 p.1*x (.val p) := by simp [R,incoming,mul_ite]
  have last : S d = z.pot p d p.2*x (.val p) := by simp [S,outgoing,mul_ite]
  have eq (i) (l : i ∈ range d) : R (i+1) - S i =
      ∑ e : Edge V, (z.pot p (i+1) e.2-z.pot p i e.1)*flow G x p i e := by
    simp only [sub_mul,sum_sub_distrib]
    congr 1
    · rw [Fintype.sum_prod_type,sum_comm]
      simp only [R,incoming,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,mul_sum]
    rw [Fintype.sum_prod_type]
    simp only [S,outgoing,(mem_range.mp l).ne,↓reduceIte,mul_sum]
  simp only [balance,mul_sub,sum_sub_distrib]
  change (∑ i ∈ range (d+1), R i) - (∑ i ∈ range (d+1), S i) = _
  rw [sum_range_succ' R,sum_range_succ S,one,last,← sum_congr rfl eq,sum_sub_distrib]
  ring
end ReachabilityPreservers.Network
