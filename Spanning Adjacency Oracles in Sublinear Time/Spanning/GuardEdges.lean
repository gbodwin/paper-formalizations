import Spanning.GuardCopies

namespace Spanning.Lower.Guard
open Finset
variable {n b N p q d k : ℕ} (L : Fin b × Vertex n ≃ Vertex N) (x : Boards n b)
    (dummy : Input n) (T : Program N p q)

abbrev Ticket (n d : ℕ) := Vertex n × Fin d
def atPort (I : Input n) (a : Ticket n d) := ((port n d a).run I).1

theorem at_index (I : Input n) (reg : ∀ v, I.degree v = d) (a : Ticket n d) :
    (atPort I a).1 = a.1 ∧ I.entry a.1 a.2.val = some (atPort I a).2 := by
  have l : a.2.val < (I.neighbors a.1).length := by rw [← Input.degree,reg];exact a.2.isLt
  have r : I.entry a.1 a.2.val = some ((I.neighbors a.1)[a.2.val]) :=
    List.getElem?_eq_getElem l
  simp only [atPort,port,Tree.run,Input.reply,r,Option.map_some,Option.getD_some]
  rw [dite_eq_left (Fin.isLt _)]
  exact ⟨trivial,rfl⟩

theorem ticket_unique (I : Input n) (reg : ∀ v, I.degree v = d) :
    Function.Injective (atPort (d := d) I) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ e
  obtain ⟨a,c⟩ := at_index I reg (v,i)
  obtain ⟨f,g⟩ := at_index I reg (w,j)
  have vw : v = w := a.symm.trans ((congrArg Prod.fst e).trans f)
  subst w
  rw [e] at c
  have h : i.val < (I.neighbors v).length := by rw [← Input.degree,reg];exact i.isLt
  have ij : i.val = j.val := (List.Nodup.getElem?_inj h (I.unique v)).mp (c.trans g.symm)
  exact Prod.ext rfl (Fin.ext ij)

theorem ticket_exists (I : Input n) (reg : ∀ v, I.degree v = d) (v w : Vertex n)
    (e : key v w ∈ I.graph) : ∃ a : Ticket n d, atPort I a = (v,w) := by
  obtain ⟨i,hi,u⟩ := List.mem_iff_getElem.mp ((I.exactList _ _).mpr e)
  let j : Fin d := ⟨i,by rw [← reg v];exact hi⟩
  have a := at_index I reg (v,j)
  refine ⟨(v,j),Prod.ext a.1 ?_⟩
  exact Option.some.inj (a.2.symm.trans ((List.getElem?_eq_getElem hi).trans (congrArg some u)))

noncomputable def accepted (d : ℕ) (j : Fin b) :=
  answers (port n d) (x j) (specialize L x dummy T j)

theorem accepted_iff (j : Fin b) (no : j ∉ touched L x T) (a : Ticket n d) :
    a ∈ accepted L x dummy T d j ↔
    respond (copies L x) T (L (j,(atPort (x j) a).1)) (L (j,(atPort (x j) a).2)) = true := by
  simp only [accepted,answers,mem_filter,mem_univ,true_and,readSlot,Screen.chain_run,
    special_run L x dummy T j no,atPort]

theorem local_spans (j : Fin b) (reg : ∀ v, (x j).degree v = d)
    (ok : Correct (copies L x) T k false) (no : j ∉ touched L x T) :
    Spans (x j).graph (projected (port n d) (x j) (accepted L x dummy T d j)) := by
  classical
  obtain ⟨H,sp,_,ans⟩ := ok
  let G := projected (port n d) (x j) (accepted L x dummy T d j)
  have within (v w : Vertex n) (e : key (L (j,v)) (L (j,w)) ∈ H) : Reach G v w := by
    have m := (copied L x _ _).mp (sp.1 e)
    simp only [arc,Equiv.symm_apply_apply,true_and] at m
    obtain ⟨a,ha⟩ := ticket_exists _ reg v w m
    apply Packed.reachable_key
    refine mem_image.mpr ⟨a,(accepted_iff L x dummy T j no a).mpr ?_,?_⟩
    · rw [ha]
      exact (ans _ _ (by simp)).mpr e
    · change key (atPort (x j) a).1 (atPort (x j) a).2 = _
      rw [ha]
  apply spans_of_edges (projected_sub _ reg _)
  intro e he
  let c := fun v : Vertex N => decide ((L.symm v).1 = j ∧ Reach G e.1 (L.symm v).2)
  have r : Reach (copies L x).graph (L (j,e.1)) (L (j,e.2)) := by
    apply Packed.reachable_key
    rw [copied]
    simpa [arc,canonical (x j).simple he] using he
  have a := (sp.2 _ _).mp r
  have same (z : Vertex N × Vertex N) (hz : z ∈ H) : c z.1 = c z.2 := by
    have eq := canonical (copies L x).simple (sp.1 hz)
    have m := (copied L x z.1 z.2).mp (by rw [eq]; exact sp.1 hz)
    by_cases h : (L.symm z.1).1 = j
    · have h' := m.1.symm.trans h
      have t := within (L.symm z.1).2 (L.symm z.2).2 (by
        have v : L (j,(L.symm z.1).2) = z.1 := by rw [← h];simp
        have w : L (j,(L.symm z.2).2) = z.2 := by rw [← h'];simp
        rwa [v,w,eq])
      have iff : Reach G e.1 (L.symm z.1).2 ↔ Reach G e.1 (L.symm z.2).2 :=
        ⟨fun u => u.trans t,fun u => u.trans t.symm⟩
      simp [c,h,h',iff]
    simp [c,h,show (L.symm z.2).1 ≠ j from fun b => h (m.1.trans b)]
  have w := constant_on_walk a same
  simpa [c,Reach.refl] using w

def lifted (z : Fin b × Ticket n d) : Vertex N × Vertex N :=
  let v := atPort (x z.1) z.2
  (L (z.1,v.1),L (z.1,v.2))

theorem lifted_inj (reg : ∀ j v, (x j).degree v = d) :
    Function.Injective (lifted (d := d) L x) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  obtain ⟨h,f⟩ := Prod.mk.inj (L.injective u)
  change i = j at h
  subst j
  exact Prod.ext rfl (ticket_unique _ (reg i) (Prod.ext f (Prod.mk.inj (L.injective v)).2))

/-- The actual global YES edges on components whose rows were not read.
On a correct run the set is contained in the successful spanning subgraph. -/
noncomputable def quietEdges :=
  (copies L x).graph.filter fun e => (L.symm e.1).1 ∉ touched L x T ∧
    respond (copies L x) T e.1 e.2 = true

theorem quiet_sub {H : Graph (Vertex N)}
    (ans : ∀ v w, (false = true → key v w ∈ (copies L x).graph) →
      (respond (copies L x) T v w = true ↔ key v w ∈ H)) :
    quietEdges L x T ⊆ H := by
  intro e he
  obtain ⟨m,_,yes⟩ := mem_filter.mp he
  rw [← canonical (copies L x).simple m]
  exact (ans _ _ (by simp)).mp yes

theorem quiet_size (ok : Correct (copies L x) T k false) : (quietEdges L x T).card ≤ k := by
  obtain ⟨_,_,size,ans⟩ := ok
  exact (card_le_card (quiet_sub L x T ans)).trans size

theorem accepted_size {s : ℕ} (reg : ∀ j v, (x j).degree v = d) (ok : Correct (copies L x) T k false)
    (small : (quietEdges L x T).card ≤ s) :
    (∑ j, (accepted L x dummy T d j).card) ≤ 2*s+p*Fintype.card (Ticket n d) := by
  obtain ⟨H,sp,_,ans⟩ := ok
  let U := (univ : Finset (Fin b × Ticket n d)).filter fun z => z.2 ∈ accepted L x dummy T d z.1
  let B := touched L x T ×ˢ (univ : Finset (Ticket n d))
  have eq : U.card = ∑ j, (accepted L x dummy T d j).card := by
    unfold U
    rw [Spanning.Lower.filter_sum,← univ_product_univ,sum_product]
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  let E := quietEdges L x T
  have a : (U \ B).card ≤ (E ∪ E.image Prod.swap).card := by
    apply card_le_card_of_injOn (lifted L x) _ (lifted_inj L x reg).injOn
    intro z hz
    obtain ⟨m,g⟩ := mem_sdiff.mp hz
    have r := (accepted_iff L x dummy T z.1
      (fun h => g (mem_product.mpr ⟨h,mem_univ _⟩)) z.2).mp (mem_filter.mp m).2
    have l : key (lifted L x z).1 (lifted L x z).2 ∈ H := (ans _ _ (by simp)).mp r
    have quiet : z.1 ∉ touched L x T := fun h => g (mem_product.mpr ⟨h,mem_univ _⟩)
    have q1 : (L.symm (lifted L x z).1).1 ∉ touched L x T := by simpa [lifted] using quiet
    have q2 : (L.symm (lifted L x z).2).1 ∉ touched L x T := by simpa [lifted] using quiet
    have l' : key (lifted L x z).1 (lifted L x z).2 ∈ E := by
      refine mem_filter.mpr ⟨sp.1 l,?_,(ans _ _ (by simp)).mpr ?_⟩
      · rcases le_total (lifted L x z).1 (lifted L x z).2 with h|h
        · simpa only [key,min_eq_left h] using q1
        simpa only [key,min_eq_right h] using q2
      · rwa [canonical (copies L x).simple (sp.1 l)]
    generalize lifted L x z = y at *
    rcases le_total y.1 y.2 with h|h
    · exact mem_union_left _ (by simpa [key,min_eq_left h,max_eq_right h] using l')
    · exact mem_union_right _ (mem_image.mpr ⟨key y.1 y.2,l',by simp [key,min_eq_right h,max_eq_left h]⟩)
  have r := (card_union_le E (E.image Prod.swap)).trans
    (Nat.add_le_add small (card_image_le.trans small))
  have g : (U ∩ B).card ≤ p*Fintype.card (Ticket n d) := by
    apply (card_le_card inter_subset_right).trans
    unfold B
    rw [card_product,card_univ]
    exact Nat.mul_le_mul_right _ (touched_size L x T)
  rw [← eq,← card_sdiff_add_card_inter U B]
  omega

end Spanning.Lower.Guard
