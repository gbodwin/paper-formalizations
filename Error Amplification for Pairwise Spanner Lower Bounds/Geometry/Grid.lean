import Geometry.Attach
open SimpleGraph Finset Final
open scoped Classical
namespace Geometry
noncomputable section

abbrev Key (r k : ℕ) := Fin r × Fin k
abbrev Group (D : Type) (a : ℕ) := D × Fin a
abbrev Track (D : Type) (a r k : ℕ) := Group D a × Key r k × Key r k
abbrev Port (D : Type) (a r k : ℕ) := Bool × Group D a × Key r k
abbrev Hub (D : Type) (a r k : ℕ) := Port D a r k × Fin r
abbrev Branch (D : Type) (a r k : ℕ) := Bool × Track D a r k
variable {C D : Type} {a r k F H U : ℕ}
def port (b : Branch D a r k) : Port D a r k :=
  (b.1,b.2.1,if b.1 then b.2.2.2 else b.2.2.1)
def hub (b : Branch D a r k) : Hub D a r k :=
  (port b, if b.1 then b.2.2.1.1 else b.2.2.2.1)
def stage (F : ℕ) (s : Bool) := if s then F else 0

structure Grid (C D : Type) (a r k F H U : ℕ) where
  len : 0 < F
  small : 0 < H
  big : 0 < U
  point : Track D a r k → ℕ → C
  height : D → C → ℤ
  M : D → ℤ
  pos : ∀ d, 1 < M d
  level : ∀ p j, j ≤ F → height p.1.1 (point p j) = p.1.2.val + (j : ℤ)*M p.1.1
  separate : ∀ p q i j, i ≤ F → j ≤ F → p.1.1 = q.1.1 →
    point p i = point q j → p = q ∧ i = j
  strict : ∀ d p i, i < F → d ≠ p.1.1 →
    |height d (point p (i+1)) - height d (point p i)| < M d
  bound : ∀ d p s, |height d (point p (stage F s))| ≤ (U : ℤ)*(M d-1)
  close : ∀ d (b c : Branch D a r k), hub b = hub c →
    |height d (point b.2 (stage F b.1)) - height d (point c.2 (stage F c.1))| ≤ (H : ℤ)*(M d-1)

namespace Grid
variable (g : Grid C D a r k F H U)

def core := fromRel fun x y => ∃ p i, i < F ∧ x = g.point p i ∧ y = g.point p (i+1)
abbrev Index (D : Type) (a r k F : ℕ) := Track D a r k × Fin F
def arc (w : Index D a r k F) := s(g.point w.1 w.2.val,g.point w.1 (w.2.val+1))

lemma delta (p : Track D a r k) (i : ℕ) (hi : i < F) :
    g.height p.1.1 (g.point p (i+1)) - g.height p.1.1 (g.point p i) = g.M p.1.1 := by
  rw [g.level p _ hi,g.level p _ hi.le]; push_cast; ring

lemma identify {p q : Track D a r k} {i j : ℕ} (hi : i < F) (hj : j < F)
    (h : s(g.point p i,g.point p (i+1)) = s(g.point q j,g.point q (j+1))) :
    p = q ∧ i = j := by
  have u := g.delta p i hi
  have v : |g.height p.1.1 (g.point q (j+1)) - g.height p.1.1 (g.point q j)| = g.M p.1.1 := by
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← h₁,← h₂,u,abs_of_pos (by have := g.pos p.1.1; omega)]
    · rw [← h₁,← h₂,abs_sub_comm,u,abs_of_pos (by have := g.pos p.1.1; omega)]
  have same : p.1.1 = q.1.1 := by
    by_contra hn
    exact v.not_lt (g.strict _ q j hj hn)
  rcases Sym2.eq_iff.mp h with ⟨h₁,_⟩|⟨h₁,h₂⟩
  · exact g.separate _ _ _ _ hi.le hj.le same h₁
  · have eq := g.delta q j hj
    rw [h₁,h₂,same] at u
    have := g.pos q.1.1
    omega

def embed : Index D a r k F ↪ Sym2 C where
  toFun := g.arc
  inj' := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    obtain ⟨rfl,e⟩ := g.identify (p := p) (q := q) i.isLt j.isLt h
    exact Prod.ext rfl (Fin.ext e)

lemma walk (p : Track D a r k) :
    ∃ w : g.core.Walk (g.point p 0) (g.point p F), w.length = F := by
  apply Bundle.chain
  intro i hi
  refine (fromRel_adj ..).mpr ⟨?_,.inl ⟨p,i,hi,rfl,rfl⟩⟩
  intro eq
  have := (g.separate p p _ _ hi.le hi rfl eq).2
  omega

def color (w : Index D a r k F) : Label C where
  val := g.height w.1.1.1
  side := fun x => ∃ p i, i ≤ F ∧ g.point p i = x ∧ p.1 = w.1.1 ∧
    p.2.1 = w.1.2.1 ∧ (p.2.2 = w.1.2.2 → i ≤ w.2.val)

lemma on_track (w : Index D a r k F) (p : Track D a r k)
    (same : w.1.1.1 = p.1.1) (i : ℕ) (hi : i ≤ F) :
    (g.color w).side (g.point p i) ↔
      p.1 = w.1.1 ∧ p.2.1 = w.1.2.1 ∧ (p.2.2 = w.1.2.2 → i ≤ w.2.val) := by
  constructor
  · rintro ⟨q,j,hj,eq,hq,h⟩
    obtain ⟨rfl,rfl⟩ := g.separate _ _ _ _ hj hi ((congrArg Prod.fst hq).trans same) eq
    exact ⟨hq,h⟩
  · exact fun h => ⟨p,i,hi,rfl,h⟩

theorem valid (w : Index D a r k F) :
    Valid g.core (g.color w) (g.M w.1.1.1) (g.arc w) := by
  intro x y adj
  simp only [color]
  have po := g.pos w.1.1.1
  rcases (fromRel_adj ..).mp adj with ⟨_,⟨p,i,hi,rfl,rfl⟩|⟨p,i,hi,rfl,rfl⟩⟩
  · by_cases same : w.1.1.1 = p.1.1
    · have delta := g.delta p i hi
      rw [← same] at delta
      refine ⟨by omega,fun _ left right => ?_⟩
      obtain ⟨h₁,h₂,h₃⟩ := (g.on_track w p same i hi.le).mp left
      have bad := mt (g.on_track w p same (i+1) hi).mpr right
      have h₄ : p.2.2 = w.1.2.2 := by
        by_contra ne
        exact bad ⟨h₁,h₂,fun e => (ne e).elim⟩
      have hi' := h₃ h₄
      have hgt : ¬ i+1 ≤ w.2.val := fun t => bad ⟨h₁,h₂,fun _ => t⟩
      have ep : p = w.1 := Prod.ext h₁ (Prod.ext h₂ h₄)
      rw [ep,show i = w.2.val by omega]; rfl
    obtain ⟨_,lt⟩ := abs_lt.mp (g.strict _ _ _ hi same)
    exact ⟨by omega,fun eq => by omega⟩
  · by_cases same : w.1.1.1 = p.1.1
    · have h := g.delta p i hi
      rw [← same] at h
      exact ⟨by omega,fun eq => by omega⟩
    obtain ⟨lt,_⟩ := abs_lt.mp (g.strict _ _ _ hi same)
    exact ⟨by omega,fun eq => by omega⟩
end Grid
end
end Geometry
