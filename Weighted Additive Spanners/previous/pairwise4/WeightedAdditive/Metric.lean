import WeightedAdditive.Basic
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

theorem costs (G : Graph V) (c : ℝ) :
    ∃ S : Finset ℝ, ∀ {F x y a i A Z}, Path G F x y a i A Z → a ≤ c → a ∈ S := by
  obtain ⟨δ,hδ,hl⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ G.E, δ ≤ G.w e := by
    obtain ⟨δ,h,h'⟩ := exists_min_image (insert 1 (G.E.image G.w)) id
      ⟨_, mem_insert_self ..⟩
    refine ⟨δ,?_,fun e he => h' _ (mem_insert_of_mem (mem_image_of_mem _ he))⟩
    rcases mem_insert.mp h with rfl | h
    · exact zero_lt_one
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact G.pos _ he
  obtain ⟨n,hn⟩ := exists_nat_gt (c / δ)
  suffices aux : ∀ k : ℕ, ∃ S : Finset ℝ, ∀ {F x y a i A Z}, Path G F x y a i A Z →
      a ≤ k * δ → a ∈ S by
    obtain ⟨S,h⟩ := aux n
    exact ⟨S,fun p he => h p (he.trans ((div_lt_iff₀ hδ).mp hn).le)⟩
  intro k
  induction k with
  | zero =>
    refine ⟨{0},fun p h => mem_singleton.mpr (le_antisymm ?_ p.nn)⟩
    simpa using h
  | succ k ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨insert 0 (G.E.biUnion fun e => S.image (G.w e + ·)),?_⟩
    intro F x y a i A Z p h
    cases p with
    | nil => exact mem_insert_self ..
    | step e q =>
      apply mem_insert_of_mem
      refine mem_biUnion.mpr ⟨_,e,mem_image_of_mem _ (hS q ?_)⟩
      rw [Nat.cast_succ,add_mul,one_mul] at h
      linarith [hl _ e]

def Feasible (G : Graph V) (F : Ed V) (x y : V) (k : ℕ) (a : ℝ) :=
  ∃ i ≤ k, ∃ A Z, Path G F x y a i A Z

theorem minimum (h : ∃ c, Feasible G F x y i c) :
    ∃ a, Feasible G F x y i a ∧ ∀ b, Feasible G F x y i b → a ≤ b := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨S,hS⟩ := costs G c
  have mem : ∀ b ≤ c, Feasible G F x y i b → b ∈ S.filter (Feasible G F x y i) := by
    rintro b hb h
    refine mem_filter.mpr ⟨?_,h⟩
    obtain ⟨_,_,_,_,p⟩ := h
    exact hS p hb
  obtain ⟨a,ha,hl⟩ := exists_min_image _ id ⟨c,mem _ le_rfl hc⟩
  refine ⟨a,(mem_filter.mp ha).2,fun b hb => ?_⟩
  rcases le_total b c with h|h
  · exact hl _ (mem b h hb)
  exact le_trans (hl c (mem _ le_rfl hc)) h

theorem distance_exists (hc : ∃ c, Can G F x y c) :
    ∃ a, Can G F x y a ∧ ∀ b, Can G F x y b → a ≤ b := by
  obtain ⟨_,a,_,A,Z,p⟩ := hc
  obtain ⟨b,⟨m,hm,B,Y,q⟩,hb⟩ := minimum (G := G) (F := F) (x := x) (y := y)
    (i := 0) ⟨a,0,le_rfl,A,Z,p⟩
  refine ⟨b,⟨_,le_rfl,B,Y,(Nat.eq_zero_of_le_zero hm) ▸ q⟩,?_⟩
  rintro c ⟨t,ht,T,U,r⟩
  exact (hb t ⟨0,le_rfl,T,U,r⟩).trans ht

def dist (G : Graph V) (x y : V) : ℝ :=
  if h : ∃ c, Can G G.E x y c then (distance_exists h).choose else 0

theorem Can.lower (p : Can G G.E x y a) : dist G x y ≤ a := by
  have h := Exists.intro a p
  unfold dist
  rw [dite_eq_left h]
  exact (distance_exists h).choose_spec.2 a p

def Reach (G : Graph V) (x y : V) := ∃ c, Can G G.E x y c

theorem geodesic (F : Ed V) (hc : Reach G x y) :
    ∃ m A Z, Path G F x y (dist G x y) m A Z := by
  have h : Can G G.E x y (dist G x y) := by
    unfold dist
    unfold Reach at hc
    rw [dite_eq_left hc]
    exact (distance_exists hc).choose_spec.1
  obtain ⟨a,ha,A,Z,p⟩ := h
  have eq := le_antisymm ha (p.use p.sub).lower
  obtain ⟨m,q⟩ := p.change F
  exact ⟨m,A,Z,eq ▸ q⟩

theorem Path.lower (p : Path G F x y a i A Z) : dist G x y ≤ a :=
  (p.use p.sub).lower

theorem Path.cut (p : Path G F x y a i A Z) {v : V} (hv : v ∈ Z) :
    ∃ b c j k L R U T, Path G F x v b j L U ∧ Path G F v y c k R T ∧
      a = b+c ∧ i = j+k ∧ A = L ∪ R ∧ Z = U ∪ T := by
  induction p with
  | nil =>
    obtain rfl := mem_singleton.mp hv
    exact ⟨_,_,_,_,_,_,_,_,.nil _,.nil _,by simp⟩
  | @step u w _ _ _ _ _ e q ih =>
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨_,_,_,_,_,_,_,_,.nil _,.step e q,by simp⟩
    obtain ⟨_,_,_,_,_,_,_,_,r,s,rfl,rfl,rfl,rfl⟩ := ih h
    exact ⟨_,_,_,_,_,_,_,_,.step e r,s,by simp [add_assoc]⟩

theorem Path.split (p : Path G F x y a i A Z) (hj : j ≤ i) :
    ∃ v b c k L R U T, Path G F x v b j L U ∧ Path G F v y c k R T ∧
      a = b+c ∧ i = j+k ∧ A = L ∪ R ∧ Z = U ∪ T := by
  induction p generalizing j with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨_,_,_,_,_,_,_,_,.nil _,.nil _,by simp⟩
  | @step u w _ _ m _ _ e q ih =>
    by_cases h : j = 0
    · subst j
      exact ⟨_,_,_,_,_,_,_,_,.nil _,.step e q,by simp⟩
    have hm : miss F s(u,w) ≤ j := by unfold miss; split <;> omega
    obtain ⟨_,_,_,_,_,_,_,_,r,s,rfl,rfl,rfl,rfl⟩ :=
      ih (j := j - miss F s(u,w)) (by omega)
    have hstep := Path.step e r
    rw [Nat.add_sub_of_le hm] at hstep
    exact ⟨_,_,_,_,_,_,_,_,hstep,s,by simp [add_assoc]; omega⟩

def Spans (G : Graph V) (H : Ed V) (P : Finset (V × V)) (c : ℝ) :=
  H ⊆ G.E ∧ ∀ p ∈ P, Reach G p.1 p.2 → Can G H p.1 p.2 (dist G p.1 p.2 + c)

end WA
