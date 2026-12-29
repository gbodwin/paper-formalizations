import Amplification.Clique
open SimpleGraph Finset
namespace Amplification.Threshold
open scoped Classical
noncomputable section
open Sum
variable {k D : ℕ} {V : Type} {G : SimpleGraph V}

abbrev Arm (k D : ℕ) := (Fin D × Fin k) ⊕ Fin (D+1)

def root (hk : 0 < k) (d : Fin D) : Arm k D := inl (d,⟨0,hk⟩)
def tip (k D : ℕ) : Arm k D := inr (Fin.last D)
def height : Arm k D → ℕ
  | inl (_,i) => i.val
  | inr i => k+i.val

def potential (d : Fin D) : Arm k D → ℕ
  | inl (e,i) => if d = e then i.val else 2*k-i.val
  | inr i => k+i.val

def next : Arm k D → Arm k D
  | inl (d,i) => if h : i.val+1 < k then inl (d,⟨i.val+1,h⟩) else inr 0
  | inr i => if h : i.val+1 < D+1 then inr ⟨i.val+1,h⟩ else inr i

lemma vertical (a : Arm k D) :
    (a = tip k D ∧ next a = a) ∨ height (next a) = height a + 1 := by
  rcases a with ⟨d,i⟩|i
  · right
    simp only [next]
    split <;> simp [height]; omega
  · simp only [next,height,tip]
    split
    · right; rfl
    · exact Or.inl ⟨congrArg inr (Fin.ext (by simp; omega)),rfl⟩

lemma lip (d : Fin D) (a : Arm k D) :
    potential d (next a) ≤ potential d a + 1 ∧ potential d a ≤ potential d (next a) + 1 := by
  rcases a with ⟨e,i⟩|i
  · by_cases eq : d = e <;> simp only [next] <;> split <;>
      simp [potential,eq] <;> omega
  · simp only [next]; split <;> simp [potential]; omega

lemma limit (a : Arm k D) : height a ≤ k+D := by
  rcases a with ⟨_,i⟩|i <;> simp [height] <;> omega

def link (G : SimpleGraph V) (hk : 0 < k) (a b : V × Arm k D) : Prop :=
  (∃ d : Fin D, a.2 = root hk d ∧ b.2 = root hk d ∧ G.Adj a.1 b.1) ∨
    (a.1 = b.1 ∧ next a.2 = b.2)

def graph (G : SimpleGraph V) (hk : 0 < k) (D : ℕ) : SimpleGraph (V × Arm k D) :=
  fromRel (link G hk)

def point (hk : 0 < k) (d : Fin D) (x : V) := (x,root hk d)

lemma root_adj (hk : 0 < k) (d : Fin D) {x y : V} (e : G.Adj x y) :
    (graph G hk D).Adj (point hk d x) (point hk d y) :=
  (fromRel_adj ..).mpr ⟨fun he => e.ne (congrArg Prod.fst he),.inl (.inl ⟨d,rfl,rfl,e⟩)⟩

lemma ascend (G : SimpleGraph V) (hk : 0 < k) (x : V) (a : Arm k D) :
    ∃ p : (graph G hk D).Walk (x,a) (x,tip k D), p.length + height a = k+D := by
  induction hn : k+D-height a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases vertical a with ⟨rfl,_⟩|he
    · exact ⟨.nil,by simp [height,tip]⟩
    have := limit (next a)
    obtain ⟨p,hp⟩ := ih (k+D-height (next a)) (by omega) (next a) rfl
    have e : (graph G hk D).Adj (x,a) (x,next a) := by
      refine (fromRel_adj ..).mpr ⟨?_,.inl (.inr ⟨rfl,rfl⟩)⟩
      intro eq
      have ha : height a = height (next a) := congrArg (fun z => height z.2) eq
      omega
    exact ⟨.cons e p, by rw [Walk.length_cons]; omega⟩

lemma up (hk : 0 < k) (d : Fin D) {x y : V} (hr : G.Reachable x y) :
    ∃ p : (graph G hk D).Walk (point hk d x) (y,tip k D),
      p.length = G.dist x y + (k+D) := by
  obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨p,hp⟩ := ascend G hk y (root hk d)
  let f : G →g graph G hk D := ⟨point hk d, fun e => root_adj hk d e⟩
  change p.length + 0 = _ at hp
  change (graph G hk D).Walk (f y) (y,tip k D) at p
  exact ⟨(w.map f).append p,by rw [Walk.length_append,Walk.length_map,hw]; exact congrArg (G.dist x y + ·) hp⟩

lemma edge_bound [Fintype V] (G : SimpleGraph V) (hk : 0 < k) (D : ℕ) :
    (graph G hk D).edgeFinset.card ≤ D * G.edgeFinset.card + Fintype.card (V × Arm k D) := by
  let hor := (univ : Finset (Fin D)).biUnion
    (fun d => G.edgeFinset.image (Sym2.map (point hk d)))
  let ver := univ.image fun a : V × Arm k D => s(a,(a.1,next a.2))
  have cover (a b : V × Arm k D) (h : link G hk a b) : s(a,b) ∈ hor ∪ ver := by
    rcases h with ⟨d,ha,hb,e⟩|⟨he,hn⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_univ _,mem_image.mpr
        ⟨s(a.1,b.1),mem_edgeFinset.mpr e,congrArg₂ Sym2.mk (Prod.ext rfl ha.symm) (Prod.ext rfl hb.symm)⟩⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,congrArg (Sym2.mk a) (Prod.ext he hn)⟩)
  have sub : (graph G hk D).edgeFinset ⊆ hor ∪ ver := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have e' : (graph G hk D).Adj a b := mem_edgeFinset.mp he
      rcases ((fromRel_adj ..).mp e').2 with h|h
      · exact cover a b h
      · rw [Sym2.eq_swap]; exact cover b a h
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  refine Nat.add_le_add ?_ (card_image_le.trans card_univ.le)
  apply (card_biUnion_le_card_mul _ _ G.edgeFinset.card (fun _ _ => card_image_le)).trans
  simp
end
end Amplification.Threshold
