import ReachabilityPreservers.Projection
namespace ReachabilityPreservers.FM
open Finset
open scoped Classical
variable {I : Type*} {s : Finset (Expr I)} {obj : Expr I}

def Sat (s : Finset (Expr I)) (x : I → ℚ) := ∀ r ∈ s, 0 ≤ r x

theorem init (hs : ∀ r ∈ s, Aff r) (ho : Aff obj) :
    ∃ S W, Good s obj W S ∧ ∀ t x, Holds S t x → Sat s x ∧ obj x ≤ t := by
  let S : Finset (Row I) := insert (1,fun x => (-1)*obj x) (s.image (fun r => (0,r)))
  have tr (r) (m : r ∈ S) : Track s obj r := by
    rcases mem_insert.mp m with e|k
    · subst r
      refine ⟨zero_le_one,ho.times _,0,?_⟩
      simp only [neg_one_mul,one_mul,neg_add_cancel]
      exact .nil
    obtain ⟨g,y,rfl⟩ := mem_image.mp k
    refine ⟨le_rfl,hs g y,1,?_⟩
    simp only [zero_mul,add_zero]
    exact .row _ y
  have all (r : Row I) : ∃ w, r ∈ S → Uses w r.2 := by
    by_cases h : r ∈ S
    · obtain ⟨u,v⟩ := (tr r h).2.1.finite
      exact ⟨u,fun _ => v⟩
    exact ⟨∅,fun m => (h m).elim⟩
  choose w u using all
  refine ⟨S,S.biUnion w,fun r m => ⟨tr r m,fun x y z =>
    u r m x y (fun i j => z i (mem_biUnion.mpr ⟨r,m,j⟩))⟩,fun t x a => ⟨?_,?_⟩⟩
  · intro r m
    simpa using a (0,r) (mem_insert_of_mem (mem_image_of_mem _ m))
  have z := a _ (mem_insert_self _ _)
  simp only [one_mul,neg_one_mul] at z
  linarith

theorem strong (hs : ∀ r ∈ s, Aff r) (ho : Aff obj)
    (yes : ∃ y, Sat s y) (bounded : ∀ x, Sat s x → 0 ≤ obj x) :
    ∃ x m, Sat s x ∧ Mix s m (fun y => obj y - obj x) := by
  obtain ⟨S,W,h,a⟩ := init hs ho
  obtain ⟨R,b,l⟩ := eliminate h
  obtain ⟨y,u⟩ := yes
  have constant (r : Row I) (p : r ∈ R) (x : I → ℚ) : r.2 x = r.2 0 :=
    (b r p).2 x 0 (by simp)
  have z (r : Row I) (p : r ∈ R) (e : r.1 = 0) : 0 ≤ r.2 0 := by
    obtain ⟨_,m⟩ := (b r p).1.2.2
    simpa only [e,zero_mul,add_zero,constant r p y] using m.nonneg y u
  have ne : (R.filter fun r => 0 < r.1).Nonempty := by
    by_contra n
    have bad : Holds R (-1) 0 := by
      intro r p
      have e := le_antisymm (not_lt.mp (fun g => n ⟨r,mem_filter.mpr ⟨p,g⟩⟩)) (b r p).1.1
      simpa only [e,zero_mul,zero_add] using z r p e
    obtain ⟨x,g⟩ := l _ ⟨0,bad⟩
    obtain ⟨v,k⟩ := a _ _ g
    linarith [bounded x v]
  let f := fun r : Row I => -r.2 0 / r.1
  obtain ⟨j,p,t⟩ := exists_max_image _ f ne
  obtain ⟨m,v⟩ := mem_filter.mp p
  have e : Holds R (f j) 0 := by
    intro r q
    rcases (b r q).1.1.eq_or_lt with i|i
    · rw [← i,zero_mul,zero_add];exact z r q i.symm
    have k : -r.2 0 / r.1 ≤ f j := t r (mem_filter.mpr ⟨q,i⟩)
    linarith [(div_le_iff₀ i).mp k]
  obtain ⟨x,g⟩ := l _ ⟨0,e⟩
  obtain ⟨w,k⟩ := a _ _ g
  obtain ⟨c,r⟩ := (b j m).1.2.2
  have jx : 0 ≤ j.2 0 + j.1*obj x := by
    simpa only [constant j m x] using r.nonneg x w
  have eq : obj x = -j.2 0/j.1 := le_antisymm k ((div_le_iff₀ v).mpr (by linarith))
  refine ⟨x,j.1⁻¹*c,w,?_⟩
  convert r.mul _ (inv_nonneg.mpr v.le) using 1
  funext y
  simp only [constant j m y,eq]
  field_simp
  ring

/-- Separate the domain constraints, dropping their nonnegative contributions. -/
theorem minimize {p : Finset (Expr I)} (hp : ∀ r ∈ p, Aff r) (hs : ∀ r ∈ s, Aff r)
    (ho : Aff obj) (yes : ∃ y, Sat p y ∧ Sat s y) (bounded : ∀ x, Sat p x → 0 ≤ obj x) :
    ∃ x m f, Sat p x ∧ Sat s x ∧ Mix s m f ∧
      ∀ y, Sat p y → obj x + f y ≤ obj y := by
  have e (x : I → ℚ) : Sat (p ∪ s) x ↔ Sat p x ∧ Sat s x := by
    simp only [Sat,mem_union,or_imp,forall_and]
  have h : ∀ r ∈ p ∪ s, Aff r := fun r m => (mem_union.mp m).elim (hp r) (hs r)
  obtain ⟨x,_,u,v⟩ := strong h ho (by simpa only [e]) (fun y b => bounded y ((e y).mp b).1)
  obtain ⟨_,_,_,_,a,b,_,l⟩ := v.split
  refine ⟨x,_,_,((e x).mp u).1,((e x).mp u).2,b,fun y m => ?_⟩
  have t := l y
  linarith [a.nonneg y m]
end ReachabilityPreservers.FM
