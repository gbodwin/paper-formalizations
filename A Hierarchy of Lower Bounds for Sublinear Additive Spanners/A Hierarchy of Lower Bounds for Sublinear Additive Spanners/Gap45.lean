import Rail45
set_option autoImplicit false
namespace Hierarchy.Hop.Weighted
variable {V Q : Type} {G : Weighted V} {K l d N T : ℕ} {A : Cells G K}
  {P : A.Queries l Q} {q : Q} {x y : V} {H : Finset (V × V)}
  {n m i : ℕ}

namespace Rail
variable (R : Rail P q d N T x y) (inside : Inside A x y T (d+1))
  (safe : Low P q H)
include inside safe in
theorem peel (h : i < N) (w : G.Hops H x (R.exit (i+1)) n m) (lo : n < T) :
    ∃ a b c e, G.Hops H x (R.exit i) a c ∧ G.Hops H (R.entry (i+1)) (R.exit (i+1)) b e ∧
      n = a+b ∧ m = c+1+e := by
  refine R.cut inside safe (.nil x) w (R.after h) (by omega) ?_ ?_
  · unfold atLevel
    have g := R.index 0 (Nat.zero_le N)
    rw [R.first] at g
    omega
  unfold atLevel
  rw [R.same _ h,R.index _ h]
  omega

include inside safe in
theorem length (h : i ≤ N) (w : G.Hops H x (R.exit i) n m) (lo : n<T) : i ≤ m := by
  induction i generalizing n m with
  | zero => omega
  | succ i ih =>
    obtain ⟨a,b,c,e,p,_,u,v⟩ := R.peel inside safe h w lo
    have := ih (by omega) p (by omega)
    omega

include inside safe in
theorem count (h : i<N) {D B : ℕ}
    (childGap : ∀ j, 0 < j → j < N → ∀ a b, G.Hops H (R.entry j) (R.exit j) a b → b ≤ B → D ≤ a)
    (w : G.Hops H x (R.exit i) n m) (lo : n<T) :
    ∃ u v : ℕ, u+v=i ∧ u*D ≤ n ∧ v*(B+1)+i ≤ m := by
  induction i generalizing n m with
  | zero => exact ⟨0,0,by simp⟩
  | succ i ih =>
    obtain ⟨a,b,c,e,p,r,f,g⟩ := R.peel inside safe (by omega : i<N) w lo
    obtain ⟨u,v,l,o,t⟩ := ih (by omega) p (by omega)
    by_cases low : e ≤ B
    · have z := childGap _ (by omega) h b e r low
      refine ⟨u+1,v,by omega,?_,by omega⟩
      rw [Nat.succ_mul]
      omega
    refine ⟨u,v+1,by omega,by omega,?_⟩
    rw [Nat.succ_mul]
    omega

include inside safe in
theorem splitEnd (h : 0<N) (w : G.Hops H x y n m) (lo : n<T) :
    ∃ a c, G.Hops H x (R.exit (N-1)) a c ∧ a ≤ n ∧ c+1 ≤ m := by
  have u : G.Hops H x (R.exit (N-1+1)) n m := by rwa [Nat.sub_add_cancel h,R.last]
  obtain ⟨a,b,c,e,p,_,f,g⟩ := R.peel inside safe (by omega : N-1<N) u lo
  exact ⟨a,c,p,by omega,by omega⟩
end Rail

/-- Selected query in the original recursion. The only routing data
per node are those of the unexpanded quotient and its port paths. -/
inductive Spine (P : A.Queries l Q) (q : Q) : ℕ → V → V → Prop
  | leaf {u v : V} : Rail P q 0 l 1 u v → Spine P q 1 u v
  | node {u v : V} {k : ℕ} : 0 < k →
      (R : Rail P q k (2*l) ((2*l-1)^k) u v) →
      (∀ i, 0 < i → i < 2*l → Spine P q k (R.entry i) (R.exit i)) →
      Spine P q (k+1) u v

namespace Spine
theorem gap (hl : 2 ≤ l) (t : Spine P q d x y) (safe : Rail.Low P q H)
    (inside : Inside A x y ((2*l-1)^(d-1)) d)
    (w : G.Hops H x y n m) (hm : m ≤ (l-1)^d) : (l+1)^(d-1) ≤ n := by
  induction t generalizing n m with
  | @leaf u v R =>
    by_contra! f
    simp only [Nat.sub_self,pow_zero,pow_one] at f inside hm
    have z : G.Hops H u (R.exit l) n m := by rwa [R.last]
    have := R.length inside safe le_rfl z f
    omega
  | @node u v k hk R _ ih =>
    simp only [Nat.add_sub_cancel] at inside ⊢
    by_contra! f
    have lo : n < (2*l-1)^k := f.trans_le (Nat.pow_le_pow_left (by omega) k)
    obtain ⟨a,c,p,fa,fc⟩ := R.splitEnd inside safe (by omega) w lo
    have gc (j : ℕ) (b : 0 < j) (g : j < 2*l) (o t : ℕ)
        (r : G.Hops H (R.entry j) (R.exit j) o t) (ht : t ≤ (l-1)^k) :
        (l+1)^(k-1) ≤ o := by
      apply ih j b g _ r ht
      exact R.child inside g.le (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨s,b,eq,cost,num⟩ := R.count inside safe (by omega : 2*l-1<2*l) gc p
      (fa.trans_lt lo)
    have high : b < l-1 := by
      by_contra! h
      have t := Nat.mul_le_mul_right ((l-1)^k+1) h
      rw [Nat.mul_add,Nat.mul_one] at t
      rw [pow_succ'] at hm
      omega
    have z := Nat.mul_le_mul_right ((l+1)^(k-1)) (show l+1 ≤ s by omega)
    rw [← pow_succ',Nat.sub_add_cancel hk] at z
    omega

theorem lemma45 (hl : 2 ≤ l) (t : Spine P q K x y) (safe : Rail.Low P q H)
    (w : G.Hops H x y n m) (hm : m ≤ (l-1)^K) :
    G.cost x y 0 + 2*((l+1)^(K-1):ℕ) ≤ G.cost x y n := by
  have u := t.gap hl safe (fun _ _ => A.root _ _) w hm
  unfold cost
  omega

theorem direct (t : Spine P q d x y) : G.Shortest x y 0 := by
  have f {k N T : ℕ} {u v : V} (R : Rail P q k N T u v) : G.Path u v 0 := by
    have e := Trek.join (R.before le_rfl) (R.localPath N le_rfl)
    rwa [R.last] at e
  refine ⟨?_,fun _ _ => by unfold cost;omega⟩
  cases t with
  | leaf r => exact f r
  | node _ r _ => exact f r
end Spine
end Hierarchy.Hop.Weighted
