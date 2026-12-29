import Better.Reroute

namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y z c : V} {n r : ℕ}

/-- The distance in H is bounded by the induced-ball metric on all pairs
of the bottleneck layer. This allows H to contain additional edges. -/
def LayerExact (G H : SimpleGraph V) (c : V) (r : ℕ) :=
  ∀ u v : ↥(ball G c r), u.val ∈ layer G c r → v.val ∈ layer G c r →
    H.edist u.val v.val ≤ (G.induce (ball G c r : Set V)).edist u v

theorem induced_length (w : Walk (arcs G) x y n) (S : Finset V)
    (inside : ∀ j, j ≤ n → w.atV j ∈ S) (a : x ∈ S) (b : y ∈ S) :
    (G.induce (S : Set V)).edist ⟨x,a⟩ ⟨y,b⟩ ≤ n := by
  let K := G.induce (S : Set V)
  let f := fun j => (if h : j ≤ n then ⟨w.atV j,inside j h⟩ else ⟨x,a⟩ : ↥S)
  have val (j) (hj : j ≤ n) : (f j).val = w.atV j := by simp [f,hj]
  have steps (j) (hj : j < n) : (f j,f (j+1)) ∈ arcs K := by
    apply mem_arcs.mpr
    apply SimpleGraph.induce_adj.mpr
    rw [val j hj.le,val (j+1) hj]
    exact mem_arcs.mp (w.step j hj)
  let v : Walk (arcs K) ⟨x,a⟩ ⟨y,b⟩ n := ⟨f,Subtype.ext ((val 0 (by omega)).trans w.first),
    Subtype.ext ((val n le_rfl).trans w.last),steps⟩
  exact walk_bound (H := K) (fun _ _ e => mem_arcs.mp e) v

theorem inner_step (u : G.edist c x < r) (h : G.Adj x y) : y ∈ ball G c r := by
  obtain ⟨m,eq,_⟩ := ENat.le_natCast_iff.mp u.le
  have lt : m < r := by rw [eq] at u; exact_mod_cast u
  apply in_ball.mpr
  have t := G.edist_triangle (u := c) (v := x) (w := y)
  rw [eq,SimpleGraph.edist_eq_one_iff_adj.mpr h] at t
  exact t.trans (by exact_mod_cast lt)

omit [Fintype V] in
theorem excursion {A : ℕ → Prop} {i : ℕ} (hi : i < n) (l : A i) (u : A (i+1)) :
    ∃ a b, a ≤ i ∧ i < b ∧ b ≤ n ∧ (∀ j, a ≤ j → j ≤ b → A j) ∧
      (0 < a → ¬A (a-1)) ∧ (b < n → ¬A (b+1)) := by
  classical
  let L := fun a => a ≤ i ∧ ∀ j, a ≤ j → j ≤ i → A j
  let U := fun b => i < b ∧ ∀ j, i < j → j ≤ b → A j
  have left : L i := ⟨le_rfl,fun j h k => (show i = j by omega) ▸ l⟩
  have right : U (i+1) := ⟨Nat.lt_succ_self _,
    fun j h k => (show i+1 = j by omega) ▸ u⟩
  have ex : ∃ a, L a := ⟨_,left⟩
  let a := Nat.find ex
  let b := Nat.findGreatest U n
  obtain ⟨al,la⟩ : L a := Nat.find_spec ex
  obtain ⟨bl,ub⟩ : U b := Nat.findGreatest_spec hi right
  refine ⟨a,b,al,bl,Nat.findGreatest_le n,?_,?_,?_⟩
  · intro j aj jb
    rcases le_or_gt j i with h|h
    · exact la j aj h
    exact ub j h jb
  · intro pos edge
    apply Nat.find_min ex (show a-1 < a by omega)
    refine ⟨by omega,?_⟩
    intro j hj ji
    by_cases e : j = a-1
    · rwa [e]
    exact la j (by omega) ji
  · intro bn edge
    apply Nat.findGreatest_is_greatest (P := U) (show b < b+1 by omega) bn
    refine ⟨by omega,?_⟩
    intro j ij jb
    by_cases e : j = b+1
    · rwa [e]
    exact ub j ij (by omega)

theorem endpoint_or_layer (w : Walk (arcs G) x y n) {i : ℕ} (h : i ≤ n)
    (m : w.atV i ∈ ball G c r)
    (prev : 0 < i → w.atV (i-1) ∉ ball G c r) :
    w.atV i ∈ layer G c r ∨ i = 0 ∧ G.edist c x < r := by
  rcases (in_ball.mp m).eq_or_lt with e|e
  · exact Or.inl (in_layer.mpr e)
  by_cases z : i = 0
  · right; exact ⟨z,by rwa [z,w.first] at e⟩
  have step := mem_arcs.mp (w.step (i-1) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at step
  exact False.elim (prev (by omega) (inner_step e step.symm))

theorem last_or_layer (w : Walk (arcs G) x y n) {i : ℕ} (h : i ≤ n)
    (m : w.atV i ∈ ball G c r)
    (next : i < n → w.atV (i+1) ∉ ball G c r) :
    w.atV i ∈ layer G c r ∨ i = n ∧ G.edist c y < r := by
  rcases (in_ball.mp m).eq_or_lt with e|e
  · exact Or.inl (in_layer.mpr e)
  by_cases z : i = n
  · right; exact ⟨z,by rwa [z,w.last] at e⟩
  exact False.elim (next (by omega) (inner_step e (mem_arcs.mp (w.step i (by omega)))))

end Better.Balls

namespace Better.Balls
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {x y c : V} {n r : ℕ}

theorem inside_missing (sub : H ≤ G) (h : G.edist x y = n) (w : Walk (arcs G) x y n)
    (opt : ∀ v : Walk (arcs G) x y n, (missing H w).card ≤ (missing H v).card)
    {i : ℕ} (hi : i < n) (miss : ¬H.Adj (w.atV i) (w.atV (i+1)))
    (guarded : LayerExact G H c r)
    (l : w.atV i ∈ ball G c r) (u : w.atV (i+1) ∈ ball G c r) :
    G.edist c x < r ∨ G.edist c y < r := by
  obtain ⟨a,b,ai,ib,bn,inside,prev,next⟩ :=
    excursion (A := fun j => w.atV j ∈ ball G c r) hi l u
  have ab : a ≤ b := by omega
  have aa := inside a le_rfl ab
  have bb := inside b ab le_rfl
  rcases endpoint_or_layer w (ab.trans bn) aa prev with la|ex
  · rcases last_or_layer w bn bb next with lb|ey
    · have il := induced_length (w.portion a b ab bn) (ball G c r)
        (fun j hj => inside (a+j) (by omega) (by omega)) aa bb
      have via := (guarded ⟨_,aa⟩ ⟨_,bb⟩ la lb).trans il
      exact False.elim (miss (no_missing sub h w opt ab bn via ai ib))
    exact Or.inr ey.2
  exact Or.inl ex.2

def Free (G : SimpleGraph V) (B : Set (V × ℕ)) (x : V) :=
  ∀ c r, (c,r) ∈ B → ¬G.edist c x < r

/-- Lemma 17. The guard is required only for initialized bottleneck balls.
It compares H to precisely the induced distance, including infinity. -/
theorem lemma_seventeen {B : Set (V × ℕ)} (sub : H ≤ G)
    (init : ∀ c r, (c,r) ∈ B → LayerExact G H c r)
    (fx : Free G B x) (fy : Free G B y) (h : G.edist x y = n) :
    ∃ w : Walk (arcs G) x y n,
      ∀ i < n, ∀ c r, (c,r) ∈ B → w.atV i ∈ ball G c r →
        w.atV (i+1) ∈ ball G c r → H.Adj (w.atV i) (w.atV (i+1)) := by
  obtain ⟨w,opt⟩ := least_missing H h
  refine ⟨w,?_⟩
  intro i hi c r hc l u
  by_contra miss
  exact (inside_missing sub h w opt hi miss (init c r hc) l u).elim
    (fx c r hc) (fy c r hc)

end Better.Balls
