import SubsetFT.Undirected
namespace SubsetFT.Windows
open Std Scale
variable {n k : Nat} {s t u x : Fin n} {G H : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {a b : Refined A}

/-- The k vertices immediately before the final vertex of an optimum.
Only individual splittings are needed, avoiding a global tie-breaking hypothesis. -/
theorem backWindow (h : Best G (refineCost w) s t a) (len : k ≤ a.hops) :
    ∃ D : Hit.V n, D.Nodup ∧ D.length = k ∧ ∀ x, x ∈ D →
      ∃ b c, Walk G (refineCost w) s x b ∧ Walk G (refineCost w) x t c ∧
        a = b+c ∧ 0 < c.hops ∧ c.hops ≤ k := by
  induction k generalizing t a with
  | zero => exact ⟨[],by simp,rfl,by simp⟩
  | succ k ih =>
    have q := h.1
    cases q with
    | nil => exact False.elim (Nat.not_succ_le_zero _ len)
    | @step u v d p e =>
      have before : Best G (refineCost w) s u d :=
        ⟨p,fun _ q => (shift _ _ _).mp (h.2 (.step q e))⟩
      obtain ⟨D,nd,eq,r⟩ := ih before (Nat.le_of_succ_le_succ len)
      have nmem : u ∉ D := by
        intro hu
        obtain ⟨b,c,l,z,eq',hc,_⟩ := r u hu
        have bb : Best G (refineCost w) s u b := by
          have e' : Best G (refineCost w) s u (b+c) := eq' ▸ before
          exact e'.left l z
        have same := congrArg Refined.hops (bb.unique before)
        have add : d.hops = b.hops+c.hops := congrArg Refined.hops eq'
        omega
      refine ⟨u::D,List.nodup_cons.mpr ⟨nmem,nd⟩,by simp [eq],?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨d,_,p,.step .nil e,by rw [zero_add],Nat.zero_lt_one,Nat.succ_le_succ (Nat.zero_le _)⟩
      obtain ⟨b,c,l,z,eq',_,hc⟩ := r x m
      exact ⟨_,_,l,.step z e,by rw [eq',assoc],Nat.succ_pos _,Nat.succ_le_succ hc⟩

/-- All edges removed in H touch the center. A strictly earlier prefix
must survive, since visiting the center twice would contradict optimality. -/
theorem avoid (atU : ∀ i j, G i j → ¬ H i j → i = u ∨ j = u)
    (best : Best G (refineCost w) s u (a+b)) (p : Walk G (refineCost w) s x a)
    (q : Walk G (refineCost w) x u b) (pos : 0 < b.hops) :
    Walk H (refineCost w) s x a := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨c,d,l,r,eq⟩ := split_walk p atU bad
  have h := best.left p q
  rw [eq] at h
  have same : c = a+b := (h.left l r).unique best
  have ch : c.hops = a.hops + b.hops := congrArg Refined.hops same
  have ah : a.hops = c.hops + d.hops := congrArg Refined.hops eq
  omega

/-- When the original terminal is already close, pad its window with
all vertices and use the terminal regardless of the sampled point. -/
theorem left (atU : ∀ i j, G i j → ¬ H i j → i = u ∨ j = u)
    (best : Best G (refineCost w) s u a) (lim : k ≤ n) :
    ∃ D : Hit.V n, D.Nodup ∧ k ≤ D.length ∧ ∀ x, x ∈ D →
      ∃ y b c, (y = s ∨ y = x) ∧ Walk H (refineCost w) s y b ∧
        Walk G (refineCost w) y u c ∧ a = b+c ∧ c.hops ≤ k := by
  by_cases short : a.hops ≤ k
  · exact ⟨List.finRange n,List.nodup_finRange _,by simpa,fun _ _ =>
      ⟨s,0,a,.inl rfl,.nil,best.1,(zero_add _).symm,short⟩⟩
  obtain ⟨D,nd,len,r⟩ := backWindow best (Nat.le_of_not_ge short)
  refine ⟨D,nd,Nat.le_of_eq len.symm,?_⟩
  intro x mem
  obtain ⟨b,c,l,q,eq,hc,le⟩ := r x mem
  exact ⟨x,b,c,.inr rfl,avoid atU (eq ▸ best) l q hc,q,eq,le⟩

theorem right (atU : ∀ i j, G i j → ¬ H i j → i = u ∨ j = u)
    (best : Best G (refineCost w) u t a) (lim : k ≤ n) :
    ∃ D : Hit.V n, D.Nodup ∧ k ≤ D.length ∧ ∀ x, x ∈ D →
      ∃ y b c, (y = t ∨ y = x) ∧ Walk G (refineCost w) u y b ∧
        Walk H (refineCost w) y t c ∧ a = b+c ∧ b.hops ≤ k := by
  obtain ⟨D,nd,len,r⟩ := left (G := rev G) (H := rev H) (w := rev w)
    (fun i j e k => (atU j i e k).symm) best.flip lim
  refine ⟨D,nd,len,?_⟩
  intro x mem
  obtain ⟨y,b,c,or,h,g,eq,le⟩ := r x mem
  exact ⟨y,c,b,or,g.flip,h.flip,by rw [comm]; exact eq,le⟩
end SubsetFT.Windows
