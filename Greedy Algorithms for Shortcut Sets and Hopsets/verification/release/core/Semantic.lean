import Prepared
import Bridge
import GreedyShortcuts.ChainPaperValidity

namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}

def graph (c : Config) (u v : Fin c.n) := G c u.val v.val

theorem walk_iff (c : Config) (u v : Fin c.n) :
    W c c.n u.val v.val ↔ Reachable (graph c) u v := by
  constructor
  · suffices ∀ k ≤ c.n, ∀ a b : Fin c.n, W c k a.val b.val → Reachable (graph c) a b from
      this _ le_rfl u v
    intro k
    induction k with
    | zero =>
      intro _ a b h
      rw [W] at h
      rcases h with e|e
      · obtain rfl := Fin.ext e
        exact reachable_refl _ _
      exact reachable_edge e
    | succ k ih =>
      intro hk a b h
      rw [W] at h
      rcases h with old|⟨x,y⟩
      · exact ih (by omega) _ _ old
      let p : Fin c.n := ⟨k,hk⟩
      exact reachable_trans (ih (by omega) a p x) (ih (by omega) p b y)
  · rintro ⟨p,hp⟩
    induction p with
    | nil => exact W_refl _ _ _
    | @cons a b d e p ih =>
      obtain ⟨he,ht⟩ := (allowed_cons _ _ _).mp hp
      have h : ∀ k, W c k a.val b.val := by
        intro k
        induction k with
        | zero => exact Or.inr he
        | succ _ h => exact Or.inl h
      exact W_trans b.isLt (h _) (ih ht)

def code : Option (Fin l) → ℕ
  | none => 0
  | some i => i.val+1

structure Layout (c : Config) {l : ℕ} (T : ChainDistance.Context (Fin c.n) (Fin l)) (m : Mem)
    (H : Finset (Fin c.n × Fin c.n)) : Prop where
  source : T.G = graph c
  legal : H ⊆ candidates T.G
  colors : ∀ v : Fin c.n, word c (rd m 10 v.val) = code (label T.chains v)
  demands : ∀ s t : Fin c.n, Important c m s.val t.val ↔ (s,t) ∈ T.important
  chosen : ∀ u v : Fin c.n, rd m 13 (u.val*c.n+v.val) ≠ 0 ↔ (u,v) ∈ T.base ∪ H

structure Model (c : Config) {l : ℕ} (T : ChainDistance.Context (Fin c.n) (Fin l)) (m : Mem)
    (H : Finset (Fin c.n × Fin c.n)) : Prop extends Layout c T m H where
  bits : ∀ b, (b=1 ∨ b=13 ∨ b=19) → ∀ j, rd m b j ≤ 1
  original : ∀ u v : Fin c.n, rd m 1 (u.val*c.n+v.val) ≠ 0 ↔ T.G u v

theorem admit (T : ChainDistance.Context (Fin c.n) (Fin l)) (s u v : Fin c.n)
    (hv : Reachable T.G s v) :
    (label T.chains u = label T.chains v ∨ label T.chains v = none ∨ (s,v) ∈ T.important) ↔
    (label T.chains u = label T.chains v ∨ label T.chains v = none ∨ first T.chains s v = v) := by
  refine ⟨Or.imp_right (Or.imp_right (fun h => (T.important_spec h).2)),?_⟩
  classical
  rintro (h|h|h)
  · exact .inl h
  · exact .inr (.inl h)
  cases he : label T.chains v with
  | none => exact .inr (.inl rfl)
  | some d =>
    have hm := mem_of_label T.chains he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    have hh : (reachableIndices T.chains s d).Nonempty :=
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; exact hv⟩⟩
    simp only [first,he] at h
    exact .inr (.inr (Finset.mem_image.mpr ⟨(s,d),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
      Prod.ext rfl h⟩))

theorem code_inj : Function.Injective (code (l:=l)) := by
  intro a b
  cases a <;> cases b <;> simp [code,Fin.ext_iff]

theorem Model.mask (M : Model c T m H) (s u v : Fin c.n) :
    via c m s.val u.val v.val ↔
    DirectedPaths.augment T.G (T.base ∪ H) u v ∧
    (label T.chains u = label T.chains v ∨ label T.chains v = none ∨ (s,v) ∈ T.important) := by
  have h := space c
  have b := M.bits 19 (by decide) (s.val*c.n+v.val)
  have d := M.demands s v
  unfold Important at d
  rw [h.fits (by omega : rd m 19 (s.val*c.n+v.val) ≤ _+4*c.n*c.n*c.n)] at d
  rw [via_test h M.bits s.isLt u.isLt v.isLt,M.original,M.chosen,M.colors,M.colors,d,
    code_inj.eq_iff,show (0:ℕ) = code (none : Option (Fin l)) from rfl,code_inj.eq_iff]
  rfl

theorem Model.arc (M : Model c T m H) (s u v : Fin c.n) (hu : Reachable T.G s u) :
    via c m s.val u.val v.val ↔ T.graph H s u v := by
  rw [M.mask]
  apply and_congr_right
  intro e
  exact admit T s u v (reachable_trans hu
    ((reachable_augment_iff _ _ (T.augmentation_legal M.legal) u v).mp (reachable_edge e)))

theorem Model.cost (M : Model c T m H) (u v : Fin c.n) :
    starts c m v.val = ChainTransitionCost.present (label T.chains v) ∧
    edgeCost c m u.val v.val = ChainTransitionCost.charge (label T.chains) u v ∧
    (shared (.lit u.val) (.lit v.val)).eval c m =
      ((label T.chains u).toFinset ∩ (label T.chains v).toFinset).card := by
  have h := space c
  have col (x : Fin c.n) : (color (.lit x.val)).eval c m = code (label T.chains x) := by
    rw [color,E.eval,E.eval,h.fits (by omega : x.val ≤ _+4*c.n*c.n*c.n),M.colors]
  have z : (0:E).eval c m = 0 := h.fits (x:=0) (by omega)
  have o : word c 1 = 1 := h.fits (by omega)
  have w : word c 0 = 0 := h.fits (by omega)
  unfold starts edgeCost charge shared
  have ev (op : Op) (a b : E) : (E.bin op a b).eval c m = word c (op.apply (a.eval c m) (b.eval c m)) := by rw [E.eval]
  simp only [evalsub,evalmul,ev,col,z,Op.apply]
  unfold ChainTransitionCost.charge
  cases label T.chains u <;> cases label T.chains v <;>
    simp [ChainTransitionCost.present,code,w,o]
  rename_i a b
  by_cases e : a = b
  · subst b; simp [w,o]
  have he : a.val ≠ b.val := fun h => e (Fin.ext h)
  have dis : ({a} ∩ {b} : Finset (Fin l)) = ∅ := by ext x; simp; grind
  simp [e,he,dis,w,o]
end ShortcutRAM.Pre
