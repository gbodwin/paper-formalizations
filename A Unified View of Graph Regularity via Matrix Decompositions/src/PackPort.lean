import PackUnique
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
open LP
theorem sized {g : Guess n} (ha : Input A b) (hg : g ∈ requests d) :
    Level.Sized (Wd n (b+W d)) (flatten (dense A d g)) := by
  let u := Expr.width (Rank.ops n) (b+W d)
  have h : b+2*W d+1 ≤ u := by
    have t := Nat.le_mul_of_pos_left (b+W d+1) (show 0 < Rank.ops n by unfold Rank.ops;omega)
    unfold u Expr.width
    omega
  intro x hx
  apply fits_bits (w:=u)
  simp only [flatten,dense,SelectorRun.encode,rows_eq,emit_eq,program] at hx
  rcases List.mem_append.mp hx with e|e
  · obtain ⟨p,v,t⟩ := List.mem_flatMap.mp e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp v
    rcases List.mem_append.mp t with a|a
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp a
      exact (coeff_bits d g i j).mono (by omega)
    · obtain rfl := List.mem_singleton.mp a
      exact (rhs_bits hg i).mono (by omega)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
    exact (obj_bits ha j).mono (by omega)

abbrev Port := Store → Option Store
def Responds (F : Port) (L : DenseOptimizer n) (w s : ℕ) :=
  ∀ B : Dense, shape n B → Level.Sized w (flatten B) →
    F (table w (flatten B)) = Level.Reply.received (s+1) (L B)
theorem faithful (L : DenseOptimizer n) (w s : ℕ) : ∃ F, Responds F L w s := by
  classical
  let T := fun t B => shape n B ∧ Level.Sized w (flatten B) ∧ table w (flatten B) = t
  refine ⟨fun t => if h : ∃ B, T t B then Level.Reply.received (s+1) (L h.choose)
    else none,?_⟩
  intro B hb hv
  have p : ∃ D, T (table w (flatten B)) D := ⟨B,hb,hv,rfl⟩
  dsimp only
  rw [dite_eq_left p]
  obtain ⟨a,b,c⟩ := p.choose_spec
  have e := tableInj b hv c
  have u := unique (x:=p.choose.1) (y:=B.1) (u:=p.choose.2) (v:=B.2) a hb e
  rw [Prod.ext u.1 u.2]
theorem exactReply {F : Port} {L : DenseOptimizer n} {s : ℕ} {g : Guess n}
    (hf : Responds F L (Wd n (b+W d)) s) (ha : Input A b) (hg : g ∈ requests d) :
    F (payload (Wd n (b+W d)) A d g) =
      Level.Reply.received (s+1) (asLP L (program A d g)) :=
  hf _ (shaped g) (sized ha hg)
end GraphRegularity.Gate.Pack
