import AllSizes
import Chain
import Printed
noncomputable section
set_option autoImplicit false
namespace BBW.Extra
open Pad Cycles

variable {V : Type} {E : V → V → Prop} {g h : Weight V} {x y : V} {a b c d : ℝ}

def Common (E : V → V → Prop) (g h : Weight V) (a : ℝ) :=
  ∀ ⦃x y⦄, Path E x y → ∃ p : Path E x y, Shortest h p ∧ Approx a g p

theorem fromAll [Fintype V] (all : Preserves E h g) : Common E g h 1 := by
  intro u v p
  obtain ⟨q,hq⟩ := shortest_exists g p
  exact ⟨q,all q hq,(approx_one g q).mpr hq⟩

theorem fromOne [Fintype V] (one : OneSided E g h a) : Common E g h a := by
  intro u v p
  obtain ⟨q,hq⟩ := shortest_exists h p
  exact ⟨q,hq,one q hq⟩

theorem commonDAG [Fintype V] (dag : Acyclic E) (ne : ∃ u v, E u v)
    (pos : Positive E g) :
    ∃ h, Common E g h 1 ∧ Preserves E g h ∧ Preserves E h g ∧
      ∃ z, Aspect E h z ∧ z ≤ (Fintype.card V : ℝ) + 1 := by
  obtain ⟨w,_,s,t,r⟩ := theorem13 dag ne pos
  exact ⟨w,fromAll t,s,t,r⟩

theorem chooseAPSP [Fintype V] (s : Preserves E g h) :
    ∃ pick : ∀ t : {xy : V × V // Nonempty (Path E xy.1 xy.2)}, Path E t.val.1 t.val.2,
      ∀ t, Shortest h (pick t) ∧ Shortest g (pick t) := by
  let R := {xy : V × V // Nonempty (Path E xy.1 xy.2)}
  have hq (t : R) := shortest_exists h (Classical.choice t.property)
  exact ⟨fun t => Classical.choose (hq t),fun t =>
    ⟨Classical.choose_spec (hq t),s _ (Classical.choose_spec (hq t))⟩⟩

theorem reachableCount [Fintype V]
    [Fintype {xy : V × V // Nonempty (Path E xy.1 xy.2)}] :
    Fintype.card {xy : V × V // Nonempty (Path E xy.1 xy.2)} ≤ (Fintype.card V)^2 := by
  simpa [pow_two] using Fintype.card_le_of_injective
    (@Subtype.val (V × V) (fun xy => Nonempty (Path E xy.1 xy.2))) Subtype.val_injective

theorem approxMono (p : Path E x y) (pg : Positive E g) (le : a ≤ b) (hp : Approx a g p) :
    Approx b g p := fun q => (hp q).trans (mul_le_mul_of_nonneg_right le (q.val.nonneg pg))

theorem mono (pg : Positive E g) (ph : Positive E h) (le : c ≤ a) (hi : b ≤ d)
    (s : TwoSided E g h a b) : TwoSided E g h c d :=
  fun _ _ p hp => approxMono p pg hi (s p (approxMono p ph le hp))

theorem lowerMono {n : ℕ} {dag und : Bool} {z : ℝ} (le : a ≤ c) (hi : d ≤ b)
    (s : Lower n a b z dag und) : Lower n c d z dag und := by
  obtain ⟨W,f,F,w,num,ac,sym,pos,bd⟩ := s
  exact ⟨W,f,F,w,num,ac,sym,pos,fun k pk sk => bd k pk (mono pos pk le hi sk)⟩

theorem both17 (n : ℕ) (hn : 12 ≤ n) (a : ℝ) (hb : 1 ≤ b) :
    Lower n b a (2^(n/6)) false false := lowerMono hb le_rfl (all17 n hn a)
theorem both18 (n : ℕ) (hn : 20 ≤ n) (e : ℝ) (he : e ≤ 1/12) (hb : 1 ≤ b) :
    Lower n b (1+e) (2^(n/10)) false true := lowerMono hb le_rfl (all18 n hn e he)

theorem integerBound {z : ℝ} {B : ℕ} (ar : Aspect E g z)
    (ints : ∀ ⦃a b⦄, E a b → ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ g a b = k) :
    z ≤ B := by
  obtain ⟨pos,m,M,⟨⟨i,j,e,rfl⟩,_⟩,⟨⟨u,v,f,rfl⟩,_⟩,rfl⟩ := ar
  obtain ⟨k,l,_,eq⟩ := ints e
  obtain ⟨t,_,r,eq'⟩ := ints f
  apply (div_le_iff₀ (pos e)).mpr
  rw [eq,eq']
  exact (Nat.cast_le.mpr r).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast l))

theorem mustKeep {p : Path E x y} (u : UniqueApprox b g p)
    (s : Common E g h a) (pg : Positive E g) (le : a ≤ b) : Shortest h p := by
  obtain ⟨q,sh,ag⟩ := s p
  rw [u.2 q (approxMono q pg le ag)]
  exact sh

open Chain in
theorem commonChain {m : ℕ} (hm : 2 ≤ m) {w : Weight (Chain.Vertex m)}
    (s : Common Chain.Arc Chain.unitChain w 1) {z : ℝ} (ar : Aspect Chain.Arc w z) :
    (m : ℝ) ≤ z := by
    obtain ⟨pos,k,M,lo,hi,rfl⟩ := ar
    obtain ⟨a,b,e,rfl⟩ := lo.1
    have jump : Arc (first m) (last m) := Or.inr ⟨rfl,rfl⟩
    let j : Path Arc (first m) (last m) := ⟨.cons jump (.nil _),Walk.simple (dag hm) _⟩
    obtain ⟨p,sh,ag⟩ := s j
    obtain ⟨q,hq⟩ := line m (le_refl m)
    have sg := (approx_one _ _).mp ag ⟨q,q.simple (dag hm)⟩
    change p.val.cost unitChain ≤ q.cost unitChain at sg
    rw [hq] at sg
    have lb {x y : Vertex m} (r : Walk Arc x y) :
        ((y.val:ℝ)-x.val)*(w a b) ≤ r.cost w ∨ (m:ℝ)+1 ≤ r.cost unitChain := by
      induction r with
      | nil => left; simp [Walk.cost]
      | @cons u v l f t ih =>
        rw [Walk.cost,Walk.cost]
        have np := t.nonneg positive
        rcases f with step|⟨rfl,rfl⟩
        · have hw := lo.2 (show Arc u v from Or.inl step)
          have hv : (v.val:ℝ) = u.val+1 := by exact_mod_cast step
          rcases ih with h|h
          · left; rw [hv] at h; linarith
          · right; linarith [positive (show Arc u v from Or.inl step)]
        · right
          have ne : m ≠ 1 := by omega
          simp [unitChain,first,last,ne]
          exact np
    have pay := (lb p.val).resolve_right (by linarith)
    apply (le_div_iff₀ (pos e)).mpr
    have h := sh j
    simp [first,last] at pay
    simp only [j,Walk.cost,add_zero] at h
    exact pay.trans (h.trans (hi.2 jump))

theorem restrictCommon {m : ℕ} {w : Weight (Plus V m)} (s : Common (Arc E) (up g) w a) :
    Common E g (down w) a := by
  intro u v p
  obtain ⟨q,_⟩ := liftPath (m := m) p
  obtain ⟨z,hz,az⟩ := s q
  obtain ⟨r,eq⟩ := restrictPath z
  refine ⟨r,?_,?_⟩
  · intro t
    obtain ⟨l,c⟩ := liftPath (m := m) t
    have h1 := hz l
    rwa [eq,c] at h1
  · intro t
    obtain ⟨l,c⟩ := liftPath (m := m) t
    have h1 := az l
    rw [eq,c] at h1
    exact h1

def WeakLower (n : ℕ) (a z : ℝ) (und : Bool) :=
  ∃ (W : Type) (f : Fintype W) (F : W → W → Prop) (w : Weight W),
    @Fintype.card W f = n ∧ (und = true → SymmetricGraph F w) ∧ Positive F w ∧
      ∀ k, Positive F k → Common F w k a → ∃ t, Aspect F k t ∧ z ≤ t

theorem weakFill [Fintype V] {n : ℕ} {und : Bool} (l : Fintype.card V ≤ n)
    (s : und = true → SymmetricGraph E g) (pg : Positive E g)
    (force : ∀ h, Positive E h → Common E g h a → ∃ z, Aspect E h z ∧ b ≤ z) :
    WeakLower n a b und := by
  let m := n - Fintype.card V
  refine ⟨Plus V m,inferInstance,Arc E,up g,?_,?_,Pad.positive pg,?_⟩
  · simp only [Plus,Fintype.card_sum,Fintype.card_fin,m]; omega
  · intro u
    obtain ⟨rel,w⟩ := s u
    constructor
    · intro i j e
      cases i <;> cases j <;> try exact False.elim e
      exact rel _ _ e
    · intro i j
      cases i <;> cases j <;> try rfl
      exact w _ _
  intro w pw sw
  obtain ⟨z,ar,hz⟩ := force (down w) (fun x y e => pw (u := .inl x) (v := .inl y) e)
    (restrictCommon sw)
  exact ⟨z,preserveAspect pw ar,hz⟩

theorem commonDirected (n : ℕ) (hn : 12 ≤ n) (a : ℝ) :
    WeakLower n a (2^(n/6)) false := by
  have ha := le_max_left 1 a
  obtain ⟨num,pg,_⟩ := Directed.theorem17 (n/3-1) ha
  apply weakFill (by omega) (by simp) pg
  intro w pw sw
  obtain ⟨z,ar⟩ := aspect_exists ⟨_,_,horiz (S := tri) 0 0⟩ pw
  refine ⟨z,ar,le_trans ?_ (lemma22 (fun _ _ n' i =>
    mustKeep (Directed.lemma23 ha n' i) sw pg (le_max_right _ _)) ar)⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem commonUndirected (n : ℕ) (hn : 20 ≤ n) (a : ℝ) (ha : a ≤ 13/12) :
    WeakLower n a (2^(n/10)) true := by
  obtain ⟨num,rel,sym,pg,_⟩ := Undirected.theorem18 (n/5-1) 0 (by norm_num)
  apply weakFill (by omega) (fun _ => ⟨rel,sym⟩) pg
  intro w pw sw
  obtain ⟨z,ar⟩ := aspect_exists ⟨_,_,horiz (S := pent) 0 0⟩ pw
  refine ⟨z,ar,le_trans ?_ (lemma32 (fun _ _ n' i =>
    mustKeep (Undirected.lemma33 n' i) sw pg ha) ar)⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end BBW.Extra
