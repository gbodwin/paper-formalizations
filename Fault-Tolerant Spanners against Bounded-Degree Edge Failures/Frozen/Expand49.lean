prelude
import Toll49
namespace Blocks49
open JointCover Fabric Moving
variable {n m H W h s B : Nat} {x y : Fin n} {D G : List (LocalGraph.E n)} {w : LocalGraph.E n → Nat}

theorem ticket (hsize : m+m ≤ n) (p : 0<m)
    (cov : Covers (Coordinate.Adj (left n m)) G) (wc : Cut (Coordinate.Adj (left n m)) H w)
    (wide : 4 ≤ H) (near : Near (Coordinate.Adj (left n m)) (fun _ => 0) h (x,y)) :
    sep (Coordinate.Adj (left n m)) w H (x,y) * H * m ≤ (toll G w x+toll G w y)*2 := by
  obtain ⟨l,t,f,_⟩ := near
  have a := stable t f
  obtain ⟨Z,nd,k,z⟩ := pool hsize x
  have b := Nat.add_le_add (slice nd cov wc z) (slice nd cov wc (fun v hv => (z v hv).trans a))
  rw [←mplus] at b
  let T := toll G w x+toll G w y
  have d : T < Z.length*(T/m+1) := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ k)
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  obtain ⟨v,hv,j⟩ := small_choice (Nat.lt_of_le_of_lt b d)
  have ok (u : Fin n) (e : color m u=color m v) : ValidArc (Coordinate.Adj (left n m)) (u,v) := by
    by_cases r : u=v
    · exact .inl r
    · exact .inr (adj.mpr ⟨e,r⟩)
  have good : ∀ e ∈ [(x,v),(y,v)], ValidArc (Coordinate.Adj (left n m)) e := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact ok _ (z v hv).symm
    · exact ok _ ((z v hv).trans a).symm
  have t' := separation (w:=w) (a:=(x,y)) (L:=2) wide
    (.join (.step (x,v)) (.flip (.step (y,v)))) good (Nat.le_refl _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ t')
  rw [Nat.mul_right_comm,List.cons_append,List.nil_append,mcons,mcons,mnil,Nat.add_zero]
  exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le p).mp (Nat.le_of_lt_succ j))

theorem expands (hsize : m+m ≤ n) (p : 0<m) (wide : 4 ≤ s*h) (room : 8*W ≤ B*m) :
    Coordinate.Expands (left n m) W h s B := by
  intro D u localD G cov w wc
  have e : mass D (fun a => sep (Coordinate.Adj (left n m)) w (s*h) a * (s*h)*m) ≤
      mass D (fun a => (toll G w a.1+toll G w a.2)*2) :=
    mono (fun a ha => ticket hsize p cov wc wide (localD a ha))
  rw [mscale,mscale,mscale,mplus] at e
  rw [Nat.mul_one]
  apply Nat.le_of_mul_le_mul_right _ p
  apply Nat.le_trans e
  have l := endpointBound (G:=G) (w:=w) u false
  have r := endpointBound (G:=G) (w:=w) u true
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add l r))
  rw [Nat.mul_assoc _ B]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ room)
  rw [Nat.mul_left_comm _ 8,Nat.mul_add]
  omega
end Blocks49
