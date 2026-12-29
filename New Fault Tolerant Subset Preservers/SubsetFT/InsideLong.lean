import SubsetFT.LocalClaims
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

theorem longInside (J : Rel n) (U : Hit.V n) (L : Nat) :
    ∃ D : Edges n, D.length*L ≤ U.length*(2*U.length) ∧ Far (inside J U) L D := by
  let G := inside J U
  classical
  obtain ⟨D,nd,ok,forced⟩ := thin G L
  let H := keep G D
  let B := fun z => Classical.choose (localTrees H z U)
  have spec : ∀ z, (B z).length ≤ 2*U.length ∧ Base (inside H U) (unit n) z (B z) :=
    fun z => Classical.choose_spec (localTrees H z U)
  have pick : ∀ e, ∃ V : Hit.V n, e ∈ D → V.Nodup ∧ L ≤ V.length ∧
      ∀ z, z ∈ V → z ∈ U ∧ e ∈ B z := by
    intro e
    by_cases he : e ∈ D
    · have witness : ∃ i j d, Best G (unit n) i j d ∧ L < d ∧
          ¬Walk (keep G (D.erase e)) (unit n) i j d := by
        apply Classical.byContradiction
        intro no
        exact forced e he (fun i j d h lt => Classical.byContradiction
          (fun bad => no ⟨i,j,d,h,lt,bad⟩))
      obtain ⟨i,j,d,h,lt,no⟩ := witness
      have k : Best H (unit n) i j d :=
        ⟨ok i j d h lt,fun _ q => h.2 (q.mono (fun _ _ g => g.1))⟩
      have pos : Positive H (refineCost (unit n)) :=
        fun _ _ _ z => Nat.not_succ_le_zero 0 z.1
      rcases interior pos (raiseBest k) with ⟨_,eq⟩|⟨_,V,hv,len,path⟩
      · have : d = 0 := congrArg Refined.hops eq
        omega
      change V.length+1 = d at len
      refine ⟨V,fun _ => ⟨hv,by omega,?_⟩⟩
      intro z hz
      obtain ⟨ne,_,a,b,p,q,eq,_⟩ := path z hz
      constructor
      · cases p with
        | nil => exact False.elim (ne rfl)
        | step _ f => exact f.1.2.2
      have hsub : Sub H (inside H U) := fun _ _ f => ⟨f,f.1.2⟩
      have r := enlarge (W := U) (fun _ h => h) (spec z).2 k
        ⟨_,_,p.drop.mono hsub,q.drop.mono hsub,congrArg Refined.cost eq⟩
      apply Classical.byContradiction
      intro bad
      apply no
      exact r.mono (fun x y w => ⟨w.1.1,(List.mem_erase_of_ne
        (fun t : (x,y) = e => bad (t ▸ w.2))).mpr w.1.2⟩)
    exact ⟨[],fun h => False.elim (he h)⟩
  let W := fun e => Classical.choose (pick e)
  have count : ∀ z, z ∈ U → loads D W z ≤ 2*U.length := by
    intro z _
    apply Nat.le_trans _ (spec z).1
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro e he
    obtain ⟨a,b⟩ := List.mem_filter.mp he
    exact ((Classical.choose_spec (pick e) a).2.2 z (of_decide_eq_true b)).2
  have m := traffic D W (U) (fun e he =>
    ⟨(Classical.choose_spec (pick e) he).1,fun z hz => ((Classical.choose_spec (pick e) he).2.2 z hz).1⟩)
  have upper := sumBound _ _ _ count
  exact ⟨D,Nat.le_trans (massFloor _ _ (fun e he =>
    (Classical.choose_spec (pick e) he).2.1)) (Nat.le_trans m upper),ok⟩
end SubsetFT.Path
