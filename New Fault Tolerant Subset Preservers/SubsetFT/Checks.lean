import SubsetFT.Ties
import SubsetFT.Lower
namespace SubsetFT
variable {n : Nat}

theorem singleton_empty {G : Rel n} {w : Cost n Nat} (s : Fin n) (F : Fault n → Prop) :
    ∃ H, Preserves G H w (productPairs [s] [s]) F ∧ ∀ d, AtMost d H 0 := by
  refine ⟨fun _ _ => False,preserves_of_route (fun _ _ h => h.elim) ?_,
    fun _ => ⟨[],fun _ _ h => h.elim,Nat.le_refl _⟩⟩
  intro f _ a b h k _
  simp [productPairs] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨0,.nil,Nat.zero_le _⟩

/-- Lemma 24's metric implication. U marks vertices of the original path,
including the failed vertex. The internal detour is supplied by its two cuts. -/
theorem lemma24 {G : Rel n} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
    {w : Cost n A} {s t x u v : Fin n} {a b c : A} (U : Fin n → Prop) (hx : U x)
    (p : Walk (cut G (.vertex x)) w s u a)
    (q : Walk (fun i j => G i j ∧ ¬U i ∧ ¬U j) w u v b)
    (r : Walk (cut G (.vertex x)) w v t c)
    (best : Best (cut G (.vertex x)) w s t (a+b+c)) :
    Best (fun i j => G i j ∧ ¬U i ∧ ¬U j) w u v b := by
  have sub : Sub (fun i j => G i j ∧ ¬U i ∧ ¬U j) (cut G (.vertex x)) :=
    fun _ _ e => ⟨e.1,fun h => e.2.1 (h.symm ▸ hx),fun h => e.2.2 (h.symm ▸ hx)⟩
  exact ⟨q,fun _ z => leftShift.mp ((Scale.shift _ _ _).mp
    (best.2 ((p.append (z.mono sub)).append r)))⟩

namespace Cutoff
/-- A scalable failure of the literal weighted-distance filter on p. 15:16.
The graph is the transitive triangle on s < x < t, plus any number of isolates. -/
def triangle (s x t : Fin n) : Rel n :=
  fun u v => (u = s ∧ v = x) ∨ (u = x ∧ v = t) ∨ (u = s ∧ v = t)
def line (s x t : Fin n) : Rel n := fun u v => (u = s ∧ v = x) ∨ (u = x ∧ v = t)
def cost (s t : Fin n) (L : Nat) : Cost n Nat :=
  fun u v => if u = s ∧ v = t then 3*(L+1) else L+1

theorem cutoff_fails {s x t : Fin n} (a : s.val < x.val) (b : x.val < t.val) (L : Nat) :
    let G := triangle s x t
    let H := line s x t
    let w := cost s t L
    Forward G ∧ Positive G w ∧ Sub H G ∧
    Preserves G H w (fun _ _ => True) (fun f => f = .ok) ∧
    (∀ u v, Within G w u v L → u = v) ∧
    ¬ Preserves G H w (onePair s t) (single true true) := by
  intro G H w
  have sx : s ≠ x := by omega
  have xt : x ≠ t := by omega
  have st : s ≠ t := by omega
  have sub : Sub H G := by
    rintro u v (h|h)
    · exact .inl h
    · exact .inr (.inl h)
  have heavy : ∀ u v, L < w u v := by
    intro u v; unfold w cost; split <;> omega
  refine ⟨?_,fun u v _ => Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (heavy u v)),
    sub,preserves_of_route sub ?_,?_,?_⟩
  · rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  · rintro _ rfl u v _ k ⟨d,q,h⟩
    suffices Within (cut H .ok) w u v d from by
      obtain ⟨_,z,hz⟩ := this
      exact ⟨_,z,Nat.le_trans hz h⟩
    clear h
    induction q with
    | nil => exact ⟨0,.nil,Nat.le_refl _⟩
    | @step i j c _ e ih =>
      obtain ⟨d,p,hp⟩ := ih
      by_cases edge : H i j
      · exact ⟨_,.step p ⟨edge,trivial⟩,Nat.add_le_add_right hp _⟩
      have hst : i = s ∧ j = t := by
        rcases e.1 with h|h|h
        · exact False.elim (edge (.inl h))
        · exact False.elim (edge (.inr h))
        · exact h
      rw [hst.1] at p
      rw [hst.1,hst.2]
      have z := Walk.step (Walk.step p (v := x) ⟨.inl ⟨rfl,rfl⟩,trivial⟩)
        (v := t) ⟨.inr ⟨rfl,rfl⟩,trivial⟩
      exact ⟨_,z,by simp [w,cost,sx.symm,xt]; omega⟩
  · rintro u v ⟨_,p,h⟩
    cases p with
    | nil => rfl
    | @step i j _ _ _ => have := heavy i v; omega
  · intro pr
    have q : Walk (cut G (.vertex x)) w s t (0+w s t) :=
      .step .nil ⟨.inr (.inr ⟨rfl,rfl⟩),sx,xt.symm⟩
    obtain ⟨_,p,_⟩ := (pr.2 (.vertex x) rfl s t ⟨rfl,rfl⟩ _).mp ⟨_,q,Nat.le_refl _⟩
    have stay : ∀ {v c}, Walk (cut H (.vertex x)) w s v c → s = v := by
      intro v c r
      cases r with
      | nil => rfl
      | step _ e =>
        rcases e.1 with h|h
        · exact False.elim (e.2.2 h.2)
        · exact False.elim (e.2.1 h.1)
    exact st (stay p)
end Cutoff

namespace Comb
/-- Executable edge stream for the formal witness. Each physical edge is listed once. -/
def emit (n : Nat) : List (Fin n × Fin n × Nat) :=
  (List.finRange n).flatMap fun a =>
    ((List.finRange n).filter fun b =>
      decide (a.val < n/2 ∧ ((b.val = a.val+1 ∧ b.val < n/2) ∨ n/2 ≤ b.val))).map
        fun b => (a,b,weight a b)

theorem emit_spec {a b : Fin n} {z : Nat} :
    (a,b,z) ∈ emit n ↔ arc a b ∧ z = weight a b := by
  simp [emit,arc]
  constructor
  · rintro ⟨_,_,h,rfl,rfl,rfl⟩; exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩; exact ⟨a,b,h,rfl,rfl,rfl⟩
end Comb
end SubsetFT
