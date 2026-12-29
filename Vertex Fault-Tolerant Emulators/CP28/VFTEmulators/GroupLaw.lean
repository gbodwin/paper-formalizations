import VFTEmulators.TrialAverage
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d k Q : ℕ}
  (g : Group V k) (b : ℕ) (h : History V)

def prob (D m : ℕ) := ((D:ℚ)-1)^m / (D:ℚ)^m

def Approx (n d : ℕ) (r : Rule k Q) (ε : ℚ) :=
  ∀ (i : Fin k) (m : ℕ), m ≤ n^(i.val+2) →
    let err := prob (d^i.val) m - avg (fun x => ind (r i m x = true))
    0 ≤ err ∧ err ≤ ε

theorem multiplicity :
    (eligible g h b).card ≤ (Fintype.card V)^(g.2.2.val+2) := by
  have inj : Set.InjOn (fun z : Idx V g.2.2.val => z.2) ↑(eligible g h b) :=
    by
      intro x hu y hv eq
      exact Prod.ext ((mem_filter.mp hu).2.1.trans (mem_filter.mp hv).2.1.symm) eq
  rw [← card_image_of_injOn inj]
  apply (card_le_univ _).trans_eq
  rw [Fintype.card_congr (Equiv.vectorEquivFin V _),Fintype.card_fun,Fintype.card_fin]

theorem group_error (hd : 0 < d) (hq : 0 < Q) {r : Rule k Q} {ε : ℚ}
    (hr : Approx (Fintype.card V) d r ε) :
    let delta := avg (fun q : Space V d k Q => ind (raw b q.1 g h = true)) -
      avg (fun q : Space V d k Q => ind (quick b r q.2 g h = true))
    0 ≤ delta ∧ delta ≤ ε := by
  let : NeZero Q := ⟨hq.ne'⟩
  let : ∀ i : Fin k, NeZero (d^i.val) := fun _ => ⟨(pow_pos hd _).ne'⟩
  let : Nonempty (Length.Tape V d k) := ⟨fun _ _ => ⟨0,pow_pos hd _⟩⟩
  let i := g.2.2
  let S := eligible g h b
  have old : avg (fun q : Space V d k Q => ind (raw b q.1 g h = true)) =
      prob (d^i.val) S.card := by
    rw [average_prod (fun t : Length.Tape V d k => ind (raw b t g h = true))]
    exact (marginal (fun u : Slice V d i.val => ind (failAll S u = true))
      (fun t : Length.Tape V d k => t i) (fun t u => Function.update t i u)
      (by intros;simp) (by intros;simp)).trans (miss_rate (pow_pos hd _) S)
  have fast : avg (fun q : Space V d k Q => ind (quick b r q.2 g h = true)) =
      avg (fun x => ind (r i S.card x = true)) := by
    rw [average_snd (fun z : Seed V k Q => ind (quick b r z g h = true))]
    simp only [quick,total_eq]
    exact marginal (fun x => ind (r i S.card x = true)) (fun z : Seed V k Q => z g)
      (fun t u => Function.update t g u) (by intros;simp) (by intros;simp)
  dsimp only
  rw [old,fast]
  exact hr i S.card (multiplicity g b h)

theorem substitute (X : Input V) (f : ℕ) (hd : 0 < d) (hq : 0 < Q)
    {r : Rule k Q} {ε : ℚ} (hr : Approx (Fintype.card V) d r ε)
    (U : Finset (Group V k)) (new : g ∉ U) (p : Space V d k Q) (bad : Graph V → Prop) :
    avg (fun q => ind (bad (scan X f (mix b r (insert g U) (splice g p q))))) ≤
      avg (fun q => ind (bad (scan X f (mix b r U (splice g p q))))) + ε := by
  let : NeZero Q := ⟨hq.ne'⟩
  let : Nonempty (Length.Tape V d k) := ⟨fun _ _ => ⟨0,pow_pos hd _⟩⟩
  obtain ⟨l,Y,single⟩ := single_use X f g (mix b r U p)
  have old (q : Space V d k Q) :
      scan X f (mix b r U (splice g p q)) = Y (raw b q.1 g l) := by
    have eq : agrees g (mix b r U p) (mix b r U (splice g p q)) := by
      intro u ne h
      rw [context,ite_eq_right ne]
    rw [single _ eq,context,ite_eq_left rfl]
    simp [mix,new]
  have fast (q : Space V d k Q) :
      scan X f (mix b r (insert g U) (splice g p q)) = Y (quick b r q.2 g l) := by
    have eq : agrees g (mix b r U p) (mix b r (insert g U) (splice g p q)) := by
      intro u ne h
      rw [context,ite_eq_right ne]
      simp [mix,ne]
    rw [single _ eq,context,ite_eq_left rfl]
    simp [mix]
  simp_rw [old,fast]
  let R := fun x => ind (bad (Y x))
  rw [avg_bool (fun q : Space V d k Q => raw b q.1 g l) R,
    avg_bool (fun q : Space V d k Q => quick b r q.2 g l) R]
  obtain ⟨lo,hi⟩ := group_error g b l hd hq hr
  have low : 0 ≤ R true := by unfold R ind;split <;> norm_num
  have high : R false ≤ 1 := by unfold R ind;split <;> norm_num
  linarith only [hi,mul_nonneg (show 0 ≤ 1 + R true - R false by linarith) lo]
end
end VFTEmulators.Stream
