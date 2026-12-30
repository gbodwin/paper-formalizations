import IndWitness
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {s : Scale R} {f : V × V → R} {o : V × V → V × V} {vs : List V}
variable {L : List (Piece V)} {t r : Piece V}
variable {C : Costs V}
variable {B : ∀ d, Row C G o d} {F : V × V → Piece V}
variable {A : List (V × V)} {W : ∀ d, Row (prices s f) G o d}

theorem Hard.assign (a : Hard C G D) (pos : Positive C G) :
    ∃ o, Assigned C G D o := by
  have owners : ∀ e, ∃ d, e∈G → d∈D ∧ Required C G d e := by
    intro e
    by_cases i : e∈G
    · apply Classical.byContradiction; intro bad
      let K := select G (fun x => x≠e)
      have lt : K.length < G.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨e,i,by simp⟩
      have eq : K=G := by
        apply a K sub
        apply Keeps.preserves _ (pos.stable.defined D)
        intro d j l p
        have avoid : ∃ u, Min C G d.1 d.2 u ∧ e∉u := by
          apply Classical.byContradiction; intro no
          exact bad ⟨d,fun _ => ⟨j,⟨l,p⟩,fun u t =>
            Classical.byContradiction (fun ne => no ⟨u,t,ne⟩)⟩⟩
        obtain ⟨u,t,r⟩ := avoid
        exact ⟨u,t.1.change (fun x f => sel.mpr ⟨t.1.subset f,
          fun eq => r (eq ▸ f)⟩),t.2 _ p.1⟩
      exact Nat.ne_of_lt lt (congrArg List.length eq)
    exact ⟨e,fun m => False.elim (i m)⟩
  exact ⟨fun e => (owners e).choose,fun e => (owners e).choose_spec⟩

theorem Positive.nn (u : DenseScale s) (pos : Positive (prices s f) G) :
    ∀ e∈G, s.le s.zero (f e) := by
  intro e i
  apply (s.total _ _).resolve_right
  intro le
  apply pos _ i
  change s.le (s.add (f e) s.zero) s.zero
  rw [u.comm,s.left]
  exact le

theorem Preserves.compose (a : Preserves C G H D) (b : Preserves C H A D) :
    Preserves C G A D := by
  intro d i l p
  obtain ⟨_,m,r⟩ := a d i l p
  obtain ⟨_,q,t⟩ := b d i _ m
  exact ⟨_,q,C.trans t r⟩

theorem lemma33NN (u : DenseScale s) (dp : DP s (nonnegative s) n p k) :
    Witness33 s n p k := by
  by_cases z : k=0
  · exact ⟨[],[],fun _ => s.zero,by simp,by simp,by simp [Within],by simp [Within],
      by simp,by simp [z],by simp [Positive],by simp [Independent],
      fun K h _ => h.eq_of_length_le (Nat.zero_le _)⟩
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt (show k-1<k by omega)
  apply dp.2
  intro G D f nd dd v w size nn
  obtain ⟨g,pos,r⟩ := refinePrices (G:=G) (f:=f) u nn
  obtain ⟨H,h,b,c⟩ := dp.1 G D g nd dd v w size (pos.nn u)
  by_cases hard : Hard (prices s g) H D
  · by_cases eq : H.length=k
    · have ph : Positive (prices s g) H := fun _ i => pos _ (h.subset i)
      obtain ⟨o,a⟩ := hard.assign ph
      have got := compress ph a (h.nodup nd) dd (fun _ i => v _ (h.subset i))
      rw [eq,size] at got
      exact False.elim (no got)
    exact ⟨H,h,r H D h b,by omega⟩
  have small : ∃ K, K.Sublist H ∧ Preserves (prices s g) H K D ∧ K≠H := by
    apply Classical.byContradiction;intro m
    exact hard (fun K a t => Classical.byContradiction (fun ne => m ⟨K,a,t,ne⟩))
  obtain ⟨K,a,t,ne⟩ := small
  have l := Nat.lt_of_not_ge (fun j => ne (a.eq_of_length_le j))
  exact ⟨K,a.trans h,r K D (a.trans h) (b.compose t),by omega⟩

theorem lemma33 (u : DenseScale s) (d : Translations s) (dp : DP s (attained s) n p k) :
    Witness33 s n p k := lemma33NN u ((domainsEqual u d).mp dp)

end Bridge.Clean.Distance
