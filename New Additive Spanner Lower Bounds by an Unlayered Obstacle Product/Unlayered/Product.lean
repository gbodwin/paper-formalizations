import Unlayered.WalkEdges
import Mathlib.Data.Fintype.Sum

/-! Explicit pruned obstacle product. Unused extension slots are isolated.
The parameter m counts the interior vertices, so an extension costs m+1. -/
namespace Unlayered.Product
open Grid SimpleGraph Finset
noncomputable section
open scoped Classical

structure Config where
  ow : ℕ
  oh : ℕ
  ro : ℕ
  outer : Finset Vec
  iw : ℕ
  ih : ℕ
  ri : ℕ
  inner : Finset Vec
  ho : Conditions ow oh ro outer
  hi : Conditions iw ih ri inner
  plug : ↥outer ≃ Index iw ih ri inner
  m : ℕ

namespace Config
variable (C : Config)
abbrev O := Cell C.ow C.oh
abbrev I := Cell C.iw C.ih
abbrev Demand := Index C.ow C.oh C.ro C.outer
abbrev Node := (C.O × C.I) ⊕ ((C.O × ↥C.outer) × Fin C.m)
def inside (o : C.O) (i : C.I) : C.Node := .inl (o,i)

theorem size : Fintype.card C.Node =
    C.ow*C.oh * (C.iw*C.ih) + C.ow*C.oh * C.outer.card * C.m := by
  simp only [Node,O,I,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]

theorem size_bounds (hm : C.outer.card * C.m ≤ C.iw*C.ih) :
    C.ow*C.oh*(C.iw*C.ih) ≤ Fintype.card C.Node ∧
      Fintype.card C.Node ≤ 2*(C.ow*C.oh*(C.iw*C.ih)) := by
  rw [C.size,mul_assoc (C.ow*C.oh) C.outer.card]
  have := Nat.mul_le_mul_left (C.ow*C.oh) hm
  omega

def loc (a : C.Demand) (i : ℕ) := point C.ho a i
def label (a : C.Demand) := C.plug a.2
def input (a : C.Demand) := (C.label a).1.val
def output (a : C.Demand) := target C.hi (C.label a)
def port (a : C.Demand) (i : ℕ) := C.inside (C.loc a i) (C.input a)
def stop (a : C.Demand) (i : ℕ) := C.inside (C.loc a i) (C.output a)
def localPoint (a : C.Demand) (i j : ℕ) : C.Node :=
  C.inside (C.loc a i) (point C.hi (C.label a) j)

def slot (a : C.Demand) (i : ℕ) : ℕ → C.Node
  | 0 => C.stop a i
  | j+1 => if h : j < C.m then .inr ((C.loc a i,a.2),⟨j,h⟩) else C.port a (i+1)

theorem loc_ne {a : C.Demand} {i : ℕ} (hi : i < len C.ho a) :
    C.loc a i ≠ C.loc a (i+1) := (step_adj C.ho a hi).ne

theorem local_ne (a : C.Demand) (i : ℕ) {j : ℕ} (hj : j < len C.hi (C.label a)) :
    C.localPoint a i j ≠ C.localPoint a i (j+1) := by
  intro h
  exact (step_adj C.hi (C.label a) hj).ne (Prod.mk.inj (Sum.inl.inj h)).2

theorem slot_ne {a : C.Demand} {i : ℕ} (hi : i < len C.ho a) {j : ℕ}
    (hj : j < C.m+1) : C.slot a i j ≠ C.slot a i (j+1) := by
  cases j with
  | zero =>
    simp only [slot,stop,port,inside]
    split
    · simp
    · intro h
      exact C.loc_ne hi (Prod.mk.inj (Sum.inl.inj h)).1
  | succ j =>
    simp only [slot,dite_eq_left (show j < C.m by omega)]
    split
    · intro h
      have he := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).2
      simp at he
    · simp [port,inside]

def Rel (u v : C.Node) :=
  ∃ a : C.Demand, ∃ i < len C.ho a,
    (∃ j < len C.hi (C.label a), u = C.localPoint a i j ∧ v = C.localPoint a i (j+1)) ∨
    (∃ j < C.m+1, u = C.slot a i j ∧ v = C.slot a i (j+1))

def product := SimpleGraph.fromRel C.Rel

theorem trace_walk {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (k : ℕ) (he : ∀ j < k, G.Adj (f j) (f (j+1))) :
    ∃ p : G.Walk (f 0) (f k), p.length = k := by
  induction k with
  | zero => exact ⟨.nil,rfl⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (fun j hj => he _ (by omega))
    exact ⟨p.append (he k (by omega)).toWalk,by simp [hp]⟩

theorem first_point {w h r : ℕ} {W : Finset Vec} (hg : Conditions w h r W)
    (a : Index w h r W) : point hg a 0 = a.1.val := by
  obtain ⟨hx,hy⟩ := coords hg a (Nat.zero_le _)
  exact Grid.ext _ _ (by simpa using hx) (by simpa using hy)

theorem last_point {w h r : ℕ} {W : Finset Vec} (hg : Conditions w h r W)
    (a : Index w h r W) : point hg a (len hg a) = target hg a := by
  obtain ⟨hx,hy⟩ := coords hg a le_rfl
  obtain ⟨ha,hb⟩ := (spec hg a).choose_spec.1
  exact Grid.ext _ _ (hx.trans ha.symm) (hy.trans hb.symm)

theorem inner_walk (a : C.Demand) {i : ℕ} (hi : i < len C.ho a) :
    ∃ p : C.product.Walk (C.port a i) (C.stop a i), p.length = len C.hi (C.label a) := by
  have h := trace_walk (G := C.product) (C.localPoint a i) (len C.hi (C.label a))
    (fun j hj => (fromRel_adj _ _ _).mpr
      ⟨C.local_ne a i hj,.inl ⟨a,i,hi,.inl ⟨j,hj,rfl,rfl⟩⟩⟩)
  have h₁ : C.localPoint a i 0 = C.port a i := congrArg (C.inside (C.loc a i)) (first_point C.hi (C.label a))
  have h₂ : C.localPoint a i (len C.hi (C.label a)) = C.stop a i := congrArg (C.inside (C.loc a i)) (last_point C.hi (C.label a))
  rw [h₁,h₂] at h
  exact h

theorem connector (a : C.Demand) {i : ℕ} (hi : i < len C.ho a) :
    ∃ p : C.product.Walk (C.stop a i) (C.port a (i+1)), p.length = C.m+1 := by
  have h := trace_walk (G := C.product) (C.slot a i) (C.m+1)
    (fun j hj => (fromRel_adj _ _ _).mpr
      ⟨C.slot_ne hi hj,.inl ⟨a,i,hi,.inr ⟨j,hj,rfl,rfl⟩⟩⟩)
  have he : C.slot a i (C.m+1) = C.port a (i+1) := by rw [slot,dite_eq_right (lt_irrefl C.m)]
  rw [he] at h
  exact h

theorem prefix_path (a : C.Demand) (k : ℕ) (hk : k ≤ len C.ho a) :
    ∃ p : C.product.Walk (C.port a 0) (C.port a k),
      p.length = k*(len C.hi (C.label a) + (C.m+1)) := by
  induction k with
  | zero => exact ⟨.nil,by simp⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    obtain ⟨q,hq⟩ := C.inner_walk a hk
    obtain ⟨w,hw⟩ := C.connector a hk
    exact ⟨p.append (q.append w),by rw [Walk.length_append,Walk.length_append,hp,hq,hw,
      Nat.succ_mul]⟩

def pair (a : C.Demand) := (C.port a 0,C.port a (len C.ho a))

theorem pair_injective : Function.Injective C.pair := by
  intro a b h
  simp only [pair,port,inside,loc,first_point,last_point,Prod.mk.injEq,Sum.inl.injEq] at h
  exact demand_injective C.ho (Prod.ext h.1.1 h.2.1)

def demands := univ.image C.pair
theorem count : C.demands.card = C.ro/2*(C.oh/2)*C.outer.card := by
  rw [demands,card_image_of_injective _ C.pair_injective,card_univ,Grid.count C.ho]

theorem canonical (a : C.Demand) :
    ∃ p : C.product.Walk (C.pair a).1 (C.pair a).2,
      p.length = len C.ho a * (len C.hi (C.label a) + (C.m+1)) :=
  C.prefix_path a _ le_rfl

end Config
end
end Unlayered.Product
