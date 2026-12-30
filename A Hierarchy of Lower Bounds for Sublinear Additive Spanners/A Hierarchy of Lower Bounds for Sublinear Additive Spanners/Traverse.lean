import Height
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

variable (E : Local F J V)
theorem cross (ht : 0<t) {i : ℕ} (hi : i<2*l) {x y c} (g : goes F J P i x y c) :
    Walk (graph F J P t E) (put F J t i x c) (put F J t (i+1) y c) t := by
  have z (e : Bridge F J) :
      Walk (graph F J P t E) (beginAt F J P t e) (endAt F J P t e) t := by
    have w := walk_line (R:=graph F J P t E) (wire F J P t e) (n:=t)
      (fun _ h => Or.inl (.part h))
    simpa [wire,ht.ne'] using w
  unfold goes at g
  split at g <;> rename_i j
  · obtain ⟨a,rfl,rfl⟩ := g
    have m := z (⟨i/2,by omega⟩,x,.inl a)
    simp only [beginAt,endAt,show 2*(i/2)=i by omega] at m
    exact m
  obtain ⟨b,rfl,rfl⟩ := g
  have m := z (⟨i/2,by omega⟩,x,.inr b)
  simp only [beginAt,endAt,show 2*(i/2)+1=i by omega] at m
  exact m

theorem travel (q : Query F J) (hl : 2≤l) (ht : 0<t)
    (sym : ∀ i x u v, E i x u v → E i x v u)
    (route : ∀ i, Walk (E i (site F J q i)) (P.left q.a) (P.right q.b) d) :
    Walk (graph F J P t E) (start F J t q.x) (last F J t (request F J q).2)
      (cost l t d) := by
  have path (i : ℕ) (pos : 0 < i) (lim : i≤2*l) :
      Walk (graph F J P t E) (start F J t q.x)
      (put F J t i (site F J q i) (target F J P q (i-1))) (i*t+(i-1)*d) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have m := cross F J P E ht lim (advance F J P q i)
      rw [Nat.add_sub_cancel]
      by_cases e : i=0
      · subst i
        simpa [put,start,site0] using m
      have z := ih (by omega) (by omega)
      have w : Walk (E i (site F J q i)) (target F J P q (i-1)) (target F J P q i) d := by
        unfold target
        by_cases k : i%2=0
        · rw [ite_eq_right (show (i-1)%2≠0 by omega),ite_eq_left k]
          exact (route i).rev.mono (fun a b h => sym _ _ b a h)
        rw [ite_eq_left (show (i-1)%2=0 by omega),ite_eq_right k]
        exact route i
      have u : Walk (graph F J P t E) _ _ d :=
        w.map (put F J t i (site F J q i)) (fun a b f => Or.inl (.inner (by omega) lim f))
      rw [show (i+1)*t+i*d=i*t+(i-1)*d+d+t by
        have a : (i-1)*d+d=i*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
        rw [Nat.succ_mul];omega]
      exact (z.join u).join m
  simpa [cost,put,last,request,siteEnd,show 2*l≠0 by omega] using path (2*l) (by omega) le_rfl
end Tower
end
