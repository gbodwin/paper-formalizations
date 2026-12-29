import MLWAS.LightSeed
import MLWAS.Interval
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V]
theorem point (sub : H ⊆ G.E)
    (pre : Count G H D.x x i a) (suf : Count G H x D.y j b) (eq : i+j=D.len)
    (sm : a+b < 2*k) (e : s(x,z) ∈ H) :
    z ∈ region H D k ∧ i ≤ dist0 G D.x z + G.w s(x,z) ∧ dist0 G D.x z ≤ i+G.w s(x,z) := by
  have u := Count.edge (H := H) (sub e)
  simp only [fee,e,ite_true] at u
  have p := pre.append u
  have q := suf.rev.append u
  have bd := (G.bounds _ (sub e)).2
  have h : j+G.w s(x,z) ≤ limit D - (i+G.w s(x,z)) := by unfold limit; linarith
  have t : Within G G.E D.x z (i+G.w s(x,z)) := ⟨_,le_rfl,p.walk⟩
  obtain ⟨r,l⟩ := dist0_spec t
  have d := D.shortest _ ((r.append u.walk.rev).append suf.walk)
  refine ⟨mem_filter.mpr ⟨mem_univ _,_,⟨?_,t,⟨_,h,q.walk⟩⟩,?_⟩,by linarith,l⟩
  · linarith [nonneg Subset.rfl q.walk]
  · unfold total left right
    have m := p.minimal le_rfl
    have n := q.minimal h
    omega

theorem first_near (sub : H ⊆ G.E) (li : Light G H c)
    (p : Count G H D.x D.y D.len (a+1)) (sm : a+1 < 2*k) :
    c ≤ (region H D k).card := by
  obtain ⟨u,v,i,j,r,e,f,q,h⟩ := split_first p
  obtain ⟨A,sz,w⟩ := li _ _ e f
  rw [← sz]
  apply card_le_card
  intro z hz
  exact (point sub r (.cons e q) (by linarith)
    (by simp [fee,f]; omega) (w _ hz).1).1

variable {l : ℝ} {m : ℕ}

def later (H : Edges V) (D : Trip G) (k : ℕ) (i : ℝ) :=
  (region H D k).filter fun z => i < dist0 G D.x z

theorem many (sub : H ⊆ G.E) (li : Light G H c)
    (pre : Count G H D.x x i b) (suf : Count G H x D.y j a)
    (eq : i+j=D.len) (sm : b+a < 2*k) :
    (a/3)*c ≤ (later H D k i).card := by
  induction a using Nat.strong_induction_on generalizing x i j b with
  | h a ih =>
    by_cases small : a < 3
    · simp [Nat.div_eq_of_lt small]
    obtain ⟨r,rfl⟩ : ∃ r, a=r+3 := ⟨a-3,by omega⟩
    obtain ⟨u,v,z,f,g,h,m,n,P,Q,T,count,dist,e,miss,lo,hi⟩ := triple suf
    obtain ⟨A,sz,w⟩ := li _ _ e miss
    have now : ∀ y ∈ A, y ∈ later H D k i ∧ dist0 G D.x y ≤ i+f+g := by
      intro y hy
      obtain ⟨w1,w2⟩ := w _ hy
      obtain ⟨p,bnd,t⟩ := point (k := k) sub (pre.append P) (Q.append T) (by linarith) (by omega) w1
      exact ⟨mem_filter.mpr ⟨p,by linarith⟩,by linarith⟩
    have more := ih r (by omega) ((pre.append P).append Q) T (by linarith) (by omega)
    let B := later H D k (i+f+g)
    have dj : Disjoint A B := disjoint_left.mpr fun y ha hb =>
      (mem_filter.mp hb).2.not_ge (now y ha).2
    have inc : A ∪ B ⊆ later H D k i := by
      intro y hy
      rcases mem_union.mp hy with ha|hb
      · exact (now y ha).1
      obtain ⟨e,t⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨e,by linarith [nonneg Subset.rfl P.walk,nonneg Subset.rfl Q.walk]⟩
    apply le_trans _ (card_le_card inc)
    rw [card_union_of_disjoint dj,sz,show (r+3)/3 = r/3+1 by omega,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add_left more _

theorem packing (sub : H ⊆ G.E) (li : Light G H (5*b))
    (p : Count G H D.x D.y D.len a) (lo : k ≤ a) (sm : a < 2*k) :
    b*k ≤ (region H D k).card := by
  by_cases h : a < 3
  · obtain ⟨r,rfl⟩ : ∃ r, a=r+1 := ⟨a-1,by omega⟩
    exact (Nat.mul_comm b k).le.trans ((Nat.mul_le_mul_right b (by omega : k ≤ 5)).trans
      (first_near sub li p sm))
  have m := many sub li (Count.nil _) p (by simp) (by simpa using sm)
  apply le_trans _ (m.trans (card_filter_le ..))
  rw [← mul_assoc,mul_comm b]
  exact Nat.mul_le_mul_right _ (by omega)

end
end MLWAS.Continuous.Pack

