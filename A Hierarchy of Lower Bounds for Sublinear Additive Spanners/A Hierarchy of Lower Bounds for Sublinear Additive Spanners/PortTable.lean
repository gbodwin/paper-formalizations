import PortLift
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

def table : (nextBox F π B hl).cells.Queries l (Next F Q) where
  hit := hits R F π
  clock d a := if d < K then R.table.clock d a.unpair.2
    else (decode (Site F) a.unpair.1).1.val
  modulus d := if d < K then R.table.modulus d else F.modulus
  coord d a b := if d < K then R.table.coord d a.unpair.2 b
    else if b then (decode (Site F) a.unpair.1).2.2.val else (decode (Site F) a.unpair.1).2.1.val
  code q d := if d < K then R.table.code q.2 d else code F π R.ask q
  legal q d _ b := by
    by_cases h : d<K
    · simp only [ite_eq_left h];exact R.table.legal q.2 d h b
    simp only [ite_eq_right h]
    exact legal F _ _
  outer q r e := by
    simp only [Nat.add_sub_cancel,lt_self_iff_false,ite_false] at e
    exact injectCode F π R.ask R.inject e
  visit q d a h u := by
    by_cases j : d<K
    · simp only [hits,ite_eq_left j] at u
      obtain ⟨i,_,_,b,g,rfl⟩ := u
      simp only [ite_eq_left j,Nat.unpair_pair]
      exact R.table.visit q.2 d b j g
    have hd : d=K := by omega
    subst d
    simp only [hits,lt_self_iff_false,ite_false,ite_true] at u
    obtain ⟨i,g,rfl⟩ := u
    have k := R.positive.ne'
    simp only [lt_self_iff_false,ite_false,name,Nat.unpair_pair,undo,ite_eq_right k]
    have w : (walk F π R.ask q i).1.val=i := min_eq_left g
    rw [w]
    exact ⟨g,fun b => by unfold tick;rw [ite_eq_right k];cases b <;> rfl⟩
  next q d a b h u v e s t := by
    by_cases j : d<K
    · simp only [hits,ite_eq_left j] at u v
      obtain ⟨i,hi,gi,c,r,rfl⟩ := u
      obtain ⟨m,_,_,z,p,rfl⟩ := v
      simp only [nextBox,Substitution.build,ite_eq_left j,Nat.unpair_pair,Nat.pair_eq_pair] at e
      simp only [ite_eq_left j,Nat.unpair_pair] at s t
      have eq := inj e.1
      rw [← eq]
      apply liftLink F hl π j
      · rw [Layout.inner,walkRow F π R.ask q gi.le];exact ⟨hi,gi⟩
      exact R.table.next q.2 d c z j r p e.2 s t
    have hd : d=K := by omega
    subst d
    simp only [hits,lt_self_iff_false,ite_false,ite_true] at u v
    obtain ⟨i,g,rfl⟩ := u
    obtain ⟨m,f,rfl⟩ := v
    simp only [lt_self_iff_false,ite_false,name,Nat.unpair_pair,undo,walk,min_eq_left g,
      min_eq_left f] at s t
    exact upperLink R F hl π q g f s t
  parentHit q d a u := by
    by_cases j : d<K
    · simp only [hits,ite_eq_left j] at u
      obtain ⟨i,hi,gi,c,r,rfl⟩ := u
      have w := R.table.parentHit q.2 d c r
      simp only [hits,nextBox,Substitution.build,ite_eq_left j,Nat.unpair_pair]
      by_cases z : d+1<K
      · rw [ite_eq_left z];exact ⟨i,hi,gi,_,w,rfl⟩
      have hd : d+1=K := by omega
      rw [ite_eq_right z,ite_eq_left hd]
      rw [hd] at w
      exact ⟨i,gi.le,congrArg _ (R.root _ _ w)⟩
    have g : ¬d+1<K := by omega
    have f : d+1≠K := by omega
    simp only [hits,nextBox,Substitution.build,ite_eq_right j,ite_eq_right g,ite_eq_right f]
  readPort d a c b := if d+1<K then R.table.readPort d a.unpair.2 c b else read R F π c b
  assigned q d a h u b := by
    have g : d<K := by omega
    by_cases j : d+1<K
    · simp only [hits,ite_eq_left j] at u
      obtain ⟨i,_,_,c,r,rfl⟩ := u
      simp only [ite_eq_left j,ite_eq_left g,Nat.unpair_pair]
      exact R.table.assigned q.2 d c j r b
    simp only [ite_eq_right j,ite_eq_left g]
    have z : d=K-1 := by omega
    rw [z,read_eq];rfl

def nextData : Data (nextBox F π B hl) l (Next F Q) where
  toRoutes := nextRoutes B F hl π R.toRoutes
  table := table R F hl π
  positive := by omega
  zero _ := ite_eq_right (by omega)
  root q a e := by
    change hits R F π q (K+1) a at e
    simpa [hits] using e
end Ports
end
