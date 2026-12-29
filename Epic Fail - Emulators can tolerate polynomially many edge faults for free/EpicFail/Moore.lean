import EpicFail.BaselineLower
import EpicFail.PathBridge
noncomputable section
namespace EpicFail.Baseline
open EpicFail.Odd EpicFail.Search
variable {V : Type*} [DecidableEq V] {E H J : Edges V} {x y z : V}
  {l a b : List V} {k i d : ℕ}

omit [DecidableEq V] in
theorem same (p : (x::a).Nodup) (q : (x::b).Nodup) (len : a.length = b.length)
    (sub : edges x a ⊆ edges x b) : a = b := by
  induction a generalizing x b with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons y a ih =>
    cases b with
    | nil => simp at len
    | cons z b =>
      have head := sub (List.mem_cons_self ..)
      rw [edges,List.mem_cons] at head
      have eq := head.resolve_right (fun h =>
        (List.nodup_cons.mp q).1 (vertex_of_edge h (by simp)))
      have eyz : y = z := by
        rcases Sym2.eq_iff.mp eq with h|h
        · exact h.2
        exact h.2.trans h.1
      subst z
      have fresh := (List.nodup_cons.mp (edge_nodup p)).1
      apply congrArg (List.cons y)
      apply ih (List.nodup_cons.mp p).2 (List.nodup_cons.mp q).2 (by simpa using len)
      intro e he
      exact (List.mem_cons.mp (sub (List.mem_cons_of_mem _ he))).resolve_left
        (fun h => fresh (h ▸ he))

theorem unique (simple : ∀ x, s(x,x) ∉ E) (g : HighGirth E k)
    (p : Path E x y a) (q : Path E x y b) (la : a.length = k) (lb : b.length = k) : a = b := by
  apply same p.simple q.simple (la.trans lb.symm)
  intro e he
  by_contra no
  have inc : ∀ e ∈ edges x a ++ edges x b, e ∈ E := fun e h =>
    (List.mem_append.mp h).elim (p.inc e) (q.inc e)
  obtain ⟨C,s,hc,_⟩ := crossing_cycle simple (edge_nodup p.simple) he no
    (p.finish.trans q.finish.symm) inc
  have lt := g C (fun _ h => inc _ (List.mem_toFinset.mp (s h))) hc
  have cap := (Finset.card_le_card s).trans (List.toFinset_card_le _)
  rw [List.length_append,edges_length,edges_length,la,lb] at cap
  omega

variable [Fintype V]
def fans (E : Edges V) (x z : V) : ℕ → Finset (List V)
  | 0 => {[]}
  | i+1 => ((nbr E x).erase z).biUnion fun y => (fans E y x i).image (List.cons y)

theorem branching (dense : Dense E d) (hx : x ∈ vertices E) (z : V) (i : ℕ) :
    d^i ≤ (fans E x z i).card := by
  induction i generalizing x z with
  | zero => simp [fans]
  | succ i ih =>
    let S := (nbr E x).erase z
    let T := fun y => (fans E y x i).image (List.cons y)
    have dis : (↑S : Set V).PairwiseDisjoint T := by
      intro a _ b _ ne
      apply Finset.disjoint_left.mpr
      intro l ha hb
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_,_,eq⟩ := Finset.mem_image.mp hb
      exact ne (List.cons.inj eq).1.symm
    have count : d ≤ S.card := by
      have lt := (dense x hx).trans_le degree_bound
      unfold S
      by_cases h : z ∈ nbr E x
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    rw [fans,Finset.card_biUnion dis,pow_succ']
    refine (Nat.mul_le_mul_right _ count).trans ?_
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro y hy
    have he := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
    rw [Finset.card_image_of_injective _ (by intro a b eq; exact (List.cons.inj eq).2)]
    exact ih (Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (by simp)⟩) _

theorem fan_path (simple : ∀ x, s(x,x) ∉ E) (g : HighGirth E k)
    (len : i ≤ k) (hl : l ∈ fans E x z i) :
    Path E x (l.getLastD x) l ∧ l.length = i ∧ ∀ a b, l = a::b → a ≠ z := by
  induction i generalizing x z l with
  | zero =>
    simp only [fans,Finset.mem_singleton] at hl
    subst l
    exact ⟨⟨by simp [Within,edges],rfl,by simp⟩,rfl,by simp⟩
  | succ i ih =>
    rw [fans] at hl
    obtain ⟨y,hy,hy'⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨l,hit,rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hy
    have he := (Finset.mem_filter.mp hm).2
    have xy : x ≠ y := by rintro rfl; exact simple _ he
    obtain ⟨p,ll,first⟩ := ih (by omega) hit
    refine ⟨⟨?_,rfl,List.nodup_cons.mpr ⟨?_,p.simple⟩⟩,by simp [ll],?_⟩
    · intro e he'
      exact (List.mem_cons.mp he').elim (fun eq => eq.symm ▸ he) (p.inc _)
    · intro h
      obtain ⟨a,b,rfl⟩ := List.append_of_mem ((List.mem_cons.mp h).resolve_left xy)
      have pos : 0 < a.length := by
        cases a with
        | nil => exact (first _ _ rfl rfl).elim
        | cons => simp
      have eq : a ++ x::b = (a ++ [x]) ++ b := by simp
      have nd := p.simple
      rw [eq,← List.cons_append,List.nodup_append] at nd
      have prev : Path E y x (a ++ [x]) := by
        refine ⟨?_,List.getLastD_concat,nd.1⟩
        intro e h
        have inc := p.inc
        unfold Within at inc
        rw [eq,edges_append] at inc
        exact inc _ (List.mem_append_left _ h)
      have no := prev.no_direct (by simp; omega)
      have cy := closes (prev.change (Finset.Subset.refl _)) xy.symm no
      have lt := g _ (Finset.insert_subset_iff.mpr
        ⟨by rw [Sym2.eq_swap]; exact he,prev.sub⟩) cy
      rw [Finset.card_insert_of_notMem no,prev.size,List.length_append] at lt
      simp only [List.length_append,List.length_cons,List.length_nil] at ll lt
      omega
    · intro a b eq
      exact (List.cons.inj eq).1 ▸ ne

end EpicFail.Baseline
