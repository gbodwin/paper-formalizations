import SubsetFT.PathCompletion
namespace SubsetFT.Transfer
open Rect
variable {n k : Nat}

variable {α : Type} [DecidableEq α]

structure Code (α : Type) where
  nodes : List α
  pos : 0 < nodes.length

namespace Code
variable {C : Code α} {a b : α} {R : α → α → Prop}
def key (C : Code α) (a : α) : Fin C.nodes.length :=
  if h : a ∈ C.nodes then ⟨C.nodes.idxOf a,List.idxOf_lt_length_iff.mpr h⟩ else ⟨0,C.pos⟩
def read (C : Code α) (i : Fin C.nodes.length) := C.nodes[i.val]

theorem inverse (h : a ∈ C.nodes) : C.read (C.key a) = a := by
  simp only [read,key,dite_eq_left h]
  exact List.getElem_idxOf _
theorem inj (ha : a ∈ C.nodes) (hb : b ∈ C.nodes) (e : C.key a = C.key b) : a = b :=
  (inverse ha).symm.trans ((congrArg C.read e).trans (inverse hb))

def graph (C : Code α) (R : α → α → Prop) : Rel C.nodes.length :=
  fun i j => C.key (C.read i) = i ∧ C.key (C.read j) = j ∧ R (C.read i) (C.read j)
def pull (C : Code α) (H : Rel C.nodes.length) (emb : Fin n → α) : Rel n :=
  fun u v => H (C.key (emb u)) (C.key (emb v))

theorem edge (ha : a ∈ C.nodes) (hb : b ∈ C.nodes) (e : R a b) :
    C.graph R (C.key a) (C.key b) := by simp [graph,inverse ha,inverse hb,e]

def avoid (C : Code α) (R : α → α → Prop) (x : α) := cut (C.graph R) (.vertex (C.key x))

theorem link {x : α} (hx : x ∈ C.nodes) (ha : a ∈ C.nodes) (hb : b ∈ C.nodes)
    (ea : a ≠ x) (eb : b ≠ x) (e : R a b) : C.avoid R x (C.key a) (C.key b) :=
  ⟨edge ha hb e,fun h => ea (inj ha hx h),fun h => eb (inj hb hx h)⟩

theorem chain {H : Rel n} {d j : Nat} {s : Fin n} (f : Nat → Fin n)
    (q : Walk H (unit n) s (f j) d) {l : Nat} (le : j ≤ l)
    (edges : ∀ i, j ≤ i → i < l → H (f i) (f (i+1))) :
    Walk H (unit n) s (f l) (d+(l-j)) := by
  induction l with
  | zero => have : j = 0 := by omega
            subst j;exact q
  | succ l ih =>
    by_cases h : j ≤ l
    · have w := ih h (fun i lo hi => edges i lo (by omega))
      rw [show d+(l+1-j) = d+(l-j)+1 by omega]
      exact .step w (edges l h (by omega))
    have : j = l+1 := by omega
    subst j;simpa using q

theorem embed {G : Rel n} {H : Rel k} (f : Fin n → Fin k)
    (e : ∀ i j, G i j → H (f i) (f j)) {s t : Fin n} {a : Nat}
    (q : Walk G (unit n) s t a) : Walk H (unit k) (f s) (f t) a := by
  induction q with
  | nil => exact .nil
  | step _ h ih => exact .step ih (e _ _ h)

theorem invariant {H : Rel C.nodes.length} {x : α} {d : Nat}
    (ha : a ∈ C.nodes) (hb : b ∈ C.nodes) (sub : Sub H (C.graph R))
    (P : α → Nat → Prop) (base : P a 0)
    (step : ∀ i j m, R i j → H (C.key i) (C.key j) → i ≠ x → j ≠ x → P i m → P j (m+1))
    (q : Walk (cut H (.vertex (C.key x))) (unit _) (C.key a) (C.key b) d) : P b d := by
  suffices ∀ v d, Walk (cut H (.vertex (C.key x))) (unit _) (C.key a) v d →
      P (C.read v) d by simpa only [inverse hb] using this _ _ q
  intro v d w
  induction w with
  | nil => rwa [inverse ha]
  | @step i j m _ e ih =>
    obtain ⟨si,sj,r⟩ := sub e.1
    exact step _ _ m r (by rw [si,sj];exact e.1)
      (fun h => e.2.1 (si.symm.trans (congrArg _ h)))
      (fun h => e.2.2 (sj.symm.trans (congrArg _ h))) ih

theorem transfer {G : Rel n} {H : Rel C.nodes.length} (emb : Fin n → α)
    (inv : α → Fin n) (hi : ∀ u, inv (emb u) = u) (mem : ∀ u, emb u ∈ C.nodes)
    (base : ∀ u v, R (emb u) (emb v) → G u v) (sub : Sub H (C.graph R))
    (dir : Bool) (m : Nat)
    (forced : Sub (C.pull H emb) G → AtLeast dir (C.pull H emb) m) :
    AtLeast dir H m := by
  have h : Sub (C.pull H emb) G := by
    intro i j e
    have r := (sub e).2.2
    rw [inverse (mem i),inverse (mem j)] at r
    exact base i j r
  intro L cov
  let f := fun e : Fin C.nodes.length × Fin C.nodes.length => (inv (C.read e.1),inv (C.read e.2))
  have lift : ∀ u v, (C.key (emb u),C.key (emb v)) ∈ L → (u,v) ∈ L.map f :=
    fun u v he => List.mem_map.mpr ⟨_,he,by simp [f,inverse (mem u),inverse (mem v),hi]⟩
  have le := forced h (L.map f) (fun _ _ e => (cov e).imp (lift _ _)
    (fun z => ⟨z.1,lift _ _ z.2⟩))
  simpa using le
end Code

def Exact (H : Rel n) (s t : Fin k → Fin n) (d : Fin k → Fin k → Nat) :=
  ∀ i j, Within H (unit n) (s i) (t j) (d i j)

structure Hard (n k : Nat) where
  G : Rel n
  s : Fin k → Fin n
  t : Fin k → Fin n
  d : Fin k → Fin k → Nat
  pos : 0 < k
  opt : ∀ i j, Best G (unit n) (s i) (t j) (d i j)
  gap : ∀ i j h l, d i j ≤ d h l + k

def Hard.forces (F : Hard n k) (m : Nat) :=
  ∀ H, Sub H F.G → Exact H F.s F.t F.d → AtLeast true H m
end SubsetFT.Transfer
