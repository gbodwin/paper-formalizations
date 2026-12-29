import ShortcutComm.Bounds
import ShortcutComm.SCC

/-! Theorem 3. An explicit public protocol is uniform over the choice of
the two private inputs. Deterministic bounds hold for every coin outcome. -/

namespace ShortcutComm
noncomputable section

namespace Upper
open Chance Protocol

variable {n D t : ℕ}

def Guarantee {Y Ω : Type} (n D t C : ℕ)
    (p : Public (Input n) (Input n) Y Ω (Edges (Fin n))) : Prop :=
  ∀ A B,
    (∀ ω ∈ p.coins A B,
      rel ((p.run ω).out A B) ≤ Ahead (A ⊔ B) ∧
      ((p.run ω).out A B).card * D^3 ≤ C * (width n+1)^2 * n^2 ∧
      (p.run ω).cost A B * D^2 ≤ C * (width n+1)^2 * n^2) ∧
    Bound (p.coins A B) (fun ω => Valid (A ⊔ B) (rel ((p.run ω).out A B)) D) 1 (n^t)

open Classical in
def enumerate (G : Input n) : Edges (Fin n) := Finset.univ.filter fun e => G e.1 e.2

theorem enumerate_rel (G : Input n) : rel (enumerate G) = G := by
  funext u v
  simp [enumerate,rel]

def small (n : ℕ) : Public (Input n) (Input n) Unit Unit (Edges (Fin n)) :=
  ⟨done (),fun _ => {()},fun _ => Finset.singleton_nonempty _,
    fun _ _ => (Small.protocol (Fin n)).map enumerate⟩

theorem small_spec (hd : 1 ≤ D) (hu : D < 100) (t : ℕ) :
    Guarantee n D t (constant t) (small n) := by
  intro A B
  obtain ⟨hv,hc,hm⟩ := Small.small_spec hd hu A B
  have h1 := (envelope n t).1
  have h2 : 20000 ≤ allowance n t := by omega
  simp only [Public.run_cost,Public.run_out,small,out_map,enumerate_rel,cost_done,
    cost_map,Nat.zero_add]
  refine ⟨fun _ _ => ⟨?_,?_,le_trans hc (Nat.mul_le_mul_right _ h2)⟩,sure (fun _ _ => hv) _ _⟩
  · rw [Small.out_protocol]; exact le_rfl
  · rw [← edgeCount_rel,enumerate_rel]
    exact le_trans hm (Nat.mul_le_mul_right _ h1)

def large (n D t : ℕ) :=
  (Dags.dag (Fin n) (retune D) (amp n t)).after (SCC.scc (Fin n)) SCC.cond SCC.cond
    (fun f _ E => E ∪ SCC.stars f)

theorem large_spec (hd : 100 ≤ D) (hn : D^3 ≤ n) (t : ℕ) :
    Guarantee n D t (constant t) (large n D t) := by
  intro A B
  obtain ⟨hd',ht,hr,hn'⟩ := retune_spec hd hn
  have hn1 : 1 ≤ n := by
    have := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) D) hn
    omega
  let f := (SCC.scc (Fin n)).out A B
  let a := SCC.cond f A
  let b := SCC.cond f B
  obtain ⟨hf,hc⟩ := SCC.scc_spec A B
  have he : a ⊔ b = SCC.cond f (A ⊔ B) := SCC.cond_sup _ _ _
  have hg : DAG (a ⊔ b) := he.symm ▸ hf.dag
  have hk : (retune D)^3 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn'
  obtain ⟨hw,hp⟩ := Dags.dag_spec hg hd' hk (amp n t)
  have hsize := SCC.stars_card f
  rw [Fintype.card_fin] at hw hp hc hsize
  obtain ⟨ec,eo,eb⟩ := Public.after_eval (Dags.dag (Fin n) (retune D) (amp n t))
    (SCC.scc (Fin n)) SCC.cond SCC.cond (fun g _ E => E ∪ SCC.stars g) A B
  simp only [large,ec,eo,eb,rel_union]
  constructor
  · intro ω hω
    obtain ⟨ha,hm,hb⟩ := hw ω hω
    rw [he] at ha
    refine ⟨sup_le ?_ (SCC.stars_sound hf.toRepresents),?_,cost hn hr hc hb⟩
    · exact fun x y e => ⟨(ha x y e).1,(ha x y e).2.lift hf.sound⟩
    · exact le_trans (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)) (size hn hr hsize hm)
  · apply (shrink_error hn1 hp).mono
    intro ω _ hv
    rw [he] at hv
    exact SCC.lift hf hv ht

end Upper

/-- Theorem 3, with logarithmic exponent two and arbitrary polynomial
tail exponent t. The constant is independent of both n and D. A shared
leaf of a protocol tree is the common output of the two players. -/
theorem upper (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n D : ℕ, 1 ≤ D → D^3 ≤ n →
      ∃ (Y Ω : Type) (p : Public (Input n) (Input n) Y Ω (Edges (Fin n))),
        Upper.Guarantee n D t C p := by
  refine ⟨Upper.constant t, Nat.mul_pos (by decide) (Nat.pow_pos (by omega)),?_⟩
  intro n D hd hn
  by_cases hu : D < 100
  · exact ⟨_,_,_,Upper.small_spec hd hu t⟩
  · exact ⟨_,_,_,Upper.large_spec (by omega) hn t⟩

end
end ShortcutComm
