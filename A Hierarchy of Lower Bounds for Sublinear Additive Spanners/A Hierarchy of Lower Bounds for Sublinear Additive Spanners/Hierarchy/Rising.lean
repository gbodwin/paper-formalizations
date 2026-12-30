import Hierarchy.Paint
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper
variable {V : Type} {G : Graph V} {γ n : ℕ} {x y : V}

theorem asWalk (f : ℕ → V) (h : ∀ i, i < n → G.adj (f i) (f (i+1))) :
    ∃ p : G.simple.Walk (f 0) (f n), p.length = n ∧ ∀ i ≤ n, p.getVert i = f i := by
  induction n generalizing f with
  | zero =>
    refine ⟨.nil,rfl,?_⟩
    intro i hi
    rw [show i = 0 by omega];simp
  | succ n ih =>
    obtain ⟨p,l,k⟩ := ih (fun i => f (i+1)) (fun i hi => h _ (by omega))
    have e : G.simple.Adj (f 0) (f (0+1)) := h 0 (by omega)
    refine ⟨.cons e p,by simp [l],?_⟩
    rintro (_|i) hi
    · simp
    rw [SimpleGraph.Walk.getVert_cons_succ]
    exact k _ (by omega)

theorem asPath (f : ℕ → V) (c : V → ℕ)
    (h : ∀ i, i < n → G.adj (f i) (f (i+1)) ∧ c (f (i+1)) = c (f i)+1) :
    ∃ p : G.simple.Walk (f 0) (f n), p.IsPath ∧ p.length = n ∧ c (f n) = c (f 0)+n ∧
      ∀ i ≤ n, p.getVert i = f i := by
  obtain ⟨p,l,k⟩ := asWalk (G := G) f (n := n) (fun i u => (h i u).1)
  have rise (i : ℕ) (hi : i ≤ n) : c (f i) = c (f 0)+i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [(h i hi).2,ih (by omega),Nat.add_assoc]
  refine ⟨p,?_,l,rise _ le_rfl,k⟩
  apply (SimpleGraph.Walk.IsPath.getVert_injOn_iff p).mp
  intro i hi j hj e
  change i ≤ p.length at hi
  change j ≤ p.length at hj
  rw [k i (by omega), k j (by omega)] at e
  have := rise i (by omega)
  rw [e,rise j (by omega)] at this
  omega

def up (G : Graph V) (c : V → ℕ) (x y : V) := G.adj x y ∧ c y = c x+1

def openEdge (G : Graph V) (c : V → ℕ) (a : V × V) (x y : V) :=
  up G c x y ∧ (x,y) ≠ a

def reachable (G : Graph V) (c : V → ℕ) (a : V × V) (z : V) :=
  ∃ m, Walk (openEdge G c a) a.1 z m

theorem directedLine {R : V → V → Prop} (w : Walk R x y n) :
    ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i, i < n → R (f i) (f (i+1)) := by
  induction w with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by intros; omega⟩
  | @step a b e =>
    refine ⟨fun i => if i = 0 then a else b,rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i; exact e
  | @join x y z i j _ _ ih jh =>
    obtain ⟨f,hx,hy,p⟩ := ih
    obtain ⟨g,hy',hz,q⟩ := jh
    refine ⟨fun t => if t < i then f t else g (t-i),?_,?_,?_⟩
    · by_cases h : 0 < i
      · simp [h,hx]
      · have he : i = 0 := by omega
        subst i; simp [hy',← hy,hx]
    · simp [hz]
    · intro t ht
      by_cases h : t < i
      · by_cases he : t+1 < i
        · simpa [h,he] using p t h
        · have e : t+1=i := by omega
          have := p t h
          rw [e,hy] at this
          simp [h,e,hy',this]
      · simpa [h,show ¬t+1 < i by omega,show t+1-i=t-i+1 by omega] using
          q (t-i) (by omega)


theorem blocked (g : Girth G γ) (hg : 0 < γ) {c : V → ℕ} {f : ℕ → V}
    (h : ∀ i, i < γ → up G c (f i) (f (i+1))) :
    ¬reachable G c (f 0,f 1) (f γ) := by
  rintro ⟨i,w⟩
  obtain ⟨u,hu,hv,k⟩ := directedLine w
  change u 0 = f 0 at hu
  obtain ⟨p,hp,l,ep,lp⟩ := asPath (G := G) (n := γ) f c h
  obtain ⟨q,hq,r,eq,lq⟩ := asPath (G := G) (n := i) u c (fun i hi => (k i hi).1)
  rw [hu,hv] at eq
  have e : i = γ := by omega
  subst i
  have s : p = q.copy hu hv := unique g hp (by simpa using hq) (by simp [l,r];omega)
  have v := congrArg (fun w => w.getVert 1) s
  simp [lp 1 hg,lq 1 hg] at v
  exact (k 0 hg).2 (Prod.ext hu v.symm)
end Hierarchy.High
