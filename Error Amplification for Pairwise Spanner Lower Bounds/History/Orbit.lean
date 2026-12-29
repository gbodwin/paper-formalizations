import History.Product
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}
open Amplification.Clique


/-- Select whole diagonal translation orbits of the existing clique tokens.
No vertices or edges in the amplified graph are changed. -/
abbrev Shape (m : ℕ) (hk : 0 < k) := {i : Fin k // i ≠ ⟨0,hk⟩} → Fin m

def word (hk : 0 < k) (r : Shape m hk) (a : Fin m) (i : Fin k) : Fin m :=
  if h : i = ⟨0,hk⟩ then a else a + r ⟨i,h⟩

lemma word_inj (hk : 0 < k) {r s : Shape m hk} {a b : Fin m}
    (e : word hk r a = word hk s b) : a = b ∧ r = s := by
  have h : a = b := by simpa [word] using congrFun e ⟨0,hk⟩
  subst b
  refine ⟨rfl,?_⟩
  funext i
  simpa [word,i.property] using congrFun e i.val

def endsOf (hk : 0 < k) (R : Finset (Shape m hk)) :=
  ((R ×ˢ univ).image fun z : Shape m hk × Fin m =>
    first hk (T := (univ : Finset (Side m))) (fun i => ⟨(word hk z.1 z.2 i,0),mem_univ _⟩)) ∪
  ((R ×ˢ univ).image fun z : Shape m hk × Fin m =>
    last hk (T := (univ : Finset (Side m))) (fun i => ⟨(word hk z.1 z.2 i,1),mem_univ _⟩))

lemma few (hk : 0 < k) (R : Finset (Shape m hk)) :
    (endsOf hk R).card ≤ 2 * R.card * m := by
  apply (card_union_le ..).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp only [card_product,card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)

abbrev Pick (m : ℕ) (hk : 0 < k) := Fin m × Shape m hk × Fin m
def token (hk : 0 < k) (q : Pick m hk) : Blocks.Token (Fin m) (Fin m) k :=
  (q.1,word hk q.2.1 q.2.2)
lemma uses_ends (hk : 0 < k) (R : Finset (Shape m hk)) (q : Pick m hk) (h : q.2.1 ∈ R) :
    (family m).demand hk (token hk q) ∈ endsOf hk R ×ˢ endsOf hk R := by
  refine mem_product.mpr ⟨mem_union_left _ (mem_image.mpr
    ⟨(q.2.1,q.2.2),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩),mem_union_right _ (mem_image.mpr
    ⟨(q.2.1,q.1+q.2.2),mem_product.mpr ⟨h,mem_univ _⟩,?_⟩)⟩
  apply congrArg (last hk)
  funext i
  apply Subtype.ext
  change (word hk q.2.1 (q.1+q.2.2) i,(1:Fin 2)) = (q.1+word hk q.2.1 q.2.2 i,1)
  unfold word
  split <;> simp [add_assoc]

theorem unchanged (hk : 0 < k) (R : Finset (Shape m hk)) (H : SimpleGraph (Tiny m k))
    (h : Spans (small m k) H (endsOf hk R ×ˢ endsOf hk R) (2*k-1)) :
    R.card * m^2 ≤ H.edgeFinset.card := by
  let T : Finset (Pick m hk) := univ ×ˢ R ×ˢ univ
  let D := family m
  have color : TwoColor (base m) := ⟨Prod.snd,fun _ _ e => e⟩
  have good (q : Blocks.Token (Fin m) (Fin m) k) :
      ∃ i, D.demand hk q ∈ endsOf hk R ×ˢ endsOf hk R → D.charge i q () ∈ H.edgeSet := by
    by_cases e : D.demand hk q ∈ endsOf hk R ×ˢ endsOf hk R
    · have hr (i) : (base m).Reachable (vec (D.start q) i) (vec (D.finish q) i) :=
        (D.forced q.1 (q.2 i) ()).1
      obtain ⟨i,a⟩ := survives hk hr color h.1 (h.2 _ e)
      exact ⟨i,fun _ => a _ (D.forced q.1 (q.2 i) ())⟩
    · exact ⟨⟨0,hk⟩,fun f => (e f).elim⟩
  choose l hl using good
  have bound : T.card ≤ H.edgeFinset.card := by
    apply card_le_card_of_injOn (fun q => D.charge (l (token hk q)) (token hk q) ())
    · intro q hq
      exact mem_edgeFinset.mpr (hl _ (uses_ends hk R q (mem_product.mp (mem_product.mp hq).2).1))
    · intro q _ r _ he
      have e := D.no_collision l (a₁ := (token hk q,())) (a₂ := (token hk r,())) he
      have eq : token hk q = token hk r := congrArg Prod.fst e
      have d := word_inj hk (show word hk q.2.1 q.2.2 = word hk r.2.1 r.2.2 from congrArg Prod.snd eq)
      exact Prod.ext (show q.1 = r.1 from congrArg (fun z : Blocks.Token (Fin m) (Fin m) k => z.1) eq) (Prod.ext d.2 d.1)
  simp only [T,card_product,card_univ,Fintype.card_fin] at bound
  exact le_trans (le_of_eq (by ring)) bound
end
end History
