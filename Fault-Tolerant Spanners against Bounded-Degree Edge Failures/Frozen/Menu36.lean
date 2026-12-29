prelude
import Project36
namespace Flow36
open JointCover Host Fabric
variable {V E : Type} [DecidableEq V] {phys : E → V × V} {G : List E}
  {x y : V} {T : Table V E} {n L : Nat}

/-- The compressed output is split. Unfold multiplicities only to describe
the probability law already used in Draw35. -/
def tickets (x y : V) (n : Nat) (T : Table V E) :=
  (split x n T).flatMap fun z => List.replicate z.1 (result y z.2)

theorem count (bal : Balance phys G (delta y n) T (delta x n)) :
    (tickets x y n T).length = n := by
  rw [tickets,List.length_flatMap]
  simpa only [List.length_replicate,mass] using (decompose bal).value

theorem legal (bal : Balance phys G (delta y n) T (delta x n))
    (len : T.length ≤ L) {p : List E} (hp : p ∈ tickets x y n T) :
    Connects phys G L (x,y) p ∧ p.Nodup := by
  obtain ⟨z,hz,hu⟩ := List.mem_flatMap.mp hp
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hu
  obtain ⟨_,h,hz⟩ := (decompose bal).chain z hz
  obtain ⟨⟨ht,hl,hs⟩,hd⟩ := cleaned h
  exact ⟨⟨ht,by omega,hs⟩,hd⟩

theorem pays [DecidableEq E] (bal : Balance phys G (delta y n) T (delta x n))
    (e : E) :
    mass (tickets x y n T) (fun p => mass p (hit e)) ≤ bill T (fun _ => cost e) := by
  rw [tickets,mjoin,(decompose bal).flows]
  apply mono
  intro z hz
  have h := saving ((decompose bal).chain z hz).2.1 e
  simp only [mass,List.map_replicate,List.sum_replicate_nat]
  exact Nat.mul_le_mul_left _ h

variable {A : Type} {ends : A → V × V} {xs : List A} {D R : A → Nat}
  {c B M : Nat} {F : A → Table V E}

def menu (ends : A → V × V) (R : A → Nat) (F : A → Table V E) (a : A) :=
  tickets (ends a).1 (ends a).2 (R a) (F a)

structure Data [DecidableEq E] (ends : A → V × V) (phys : E → V × V)
    (xs : List A) (D : A → Nat) (G : List E) (L c B : Nat)
    (R : A → Nat) (F : A → Table V E) : Prop where
  labels : xs.Nodup
  active : ∀ a ∈ xs, 0 < D a
  denom : 0 < B
  limit : ∀ a ∈ xs, R a ≤ D a * B
  height : ∀ a ∈ xs, (F a).length ≤ L
  flow : ∀ a ∈ xs, Balance phys G (delta (ends a).2 (R a)) (F a) (delta (ends a).1 (R a))
  capacity : ∀ e ∈ G, mass xs (fun a => bill (F a) (fun _ => cost e)) ≤ c*B

variable [DecidableEq E] (h : Data ends phys xs D G L c B R F)
include h

theorem budget (e : E) (he : e ∈ G) :
    mass xs (fun a => mass (menu ends R F a) (fun p => mass p (hit e))) ≤ c*B :=
  Nat.le_trans (mono fun a ha => pays (h.flow a ha) e) (h.capacity e he)

/-- Exact interface to the previous multiplicative statement. -/
theorem supply (hm : 0 < M) (hd : mass xs D ≤ M)
    (approx : 100*M*(mass xs D*B) ≤ (100*M+1)*mass xs R) :
    Appendix.Supply ends phys xs D G L c M B (menu ends R F) := by
  refine ⟨h.labels,h.active,h.denom,?_,?_,?_,?_,?_,?_,budget h⟩
  · exact hm
  · exact hd
  · intro a ha
    unfold menu
    rw [count (h.flow a ha)]
    exact h.limit a ha
  · unfold menu
    rw [list_congr (g := R) (fun a ha => count (h.flow a ha))]
    exact approx
  · exact fun a ha _ hp => (legal (h.flow a ha) (h.height a ha) hp).1
  · exact fun a ha _ hp => (legal (h.flow a ha) (h.height a ha) hp).2

end Flow36
