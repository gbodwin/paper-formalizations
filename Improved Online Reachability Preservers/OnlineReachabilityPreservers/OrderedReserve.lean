import OnlineReachabilityPreservers.DetourTerminal
import OnlineReachabilityPreservers.HalfCrossingSplit

/-! Reserve an external route and protect its auxiliary arrivals.
Only the final step is allowed to use an active vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}

def Reserve (rows kept : Fin p → List (Fin n)) (h : ℕ) : Prop :=
  ∀ ⦃i x y a⦄, Before kept i x y → Route kept y x a →
    a.Nodup → i ∉ a → a.length ≤ h →
    ∀ ⦃P v u⦄, v ∈ kept P → Before kept i x u → u ≠ v →
      ∃ b, Guarded rows (fun _ z => z ≠ v) y u b ∧ b.Nodup ∧ b.length ≤ h+1 ∧
        ∀ j ∈ b, j = i ∨ kept j = []

theorem reserve_one (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (4*h)^2*∑ i, (kept i).length ∧ Reserve rows kept h := by
  classical
  obtain ⟨mid,part,first,land,labels,routes,len,spec⟩ := reserve rows ss pos
  choose b S sub apart size trail using fun i x => (routes i x).reserve_vertices
  have simple (j) := (part j).nodup (ss j)
  obtain ⟨kept,inside,second,avoid⟩ :=
    cut_incidence Prod.snd simple pos (fun a => S a.1 a.2)
      (fun a => apart _ _) (fun a => (size _ _).trans (len _ _))
  refine ⟨kept,fun j => (inside j).trans (part j),?_,?_⟩
  · rw [sq,mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ second)
  intro i x y a step around nd off short P v u on xu uv
  have xy : Before mid i x y := listBefore_of_sublist (simple i) (inside i) step
  obtain ⟨hit,le,one,excluded,small,dead⟩ := spec xy (around.lift simple inside) nd off short
  let G (_ : Fin p) (z : Fin n) := z ≠ v
  have reverse : Guarded rows G y (land i y) (b i y) := by
    refine (trail i y).mono (fun _ _ _ e => e) ?_
    intro j z hz eq
    subst z
    exact (avoid i y step.2.1 P v on hz).elim
  have live (j) (m : j ∈ b i y) : kept j = [] := by
    have e := dead j ((sub i y).subset m)
    have l := (inside j).length_le
    rw [e,List.length_nil] at l
    exact List.length_eq_zero_iff.mp (by omega)
  have nodup := one.sublist (sub i y)
  have limited := (sub i y).length_le.trans small
  have xu' := listBefore_of_sublist (ss i) ((inside i).trans (part i)) xu
  have last : Guarded rows G (land i y) u [i] :=
    .cons ⟨⟨hit,xu'.2.1,le.trans_lt xu'.2.2⟩,uv⟩ (.nil _)
  have no : i ∉ b i y := fun m => excluded ((sub i y).subset m)
  refine ⟨_,reverse.append last,List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨no,nodup⟩),
    by simp [limited],?_⟩
  intro j m
  rcases List.mem_append.mp m with old|eq
  · exact Or.inr (live j old)
  exact Or.inl (List.mem_singleton.mp eq)

end OnlineReachabilityPreservers.OrderedExpansion
