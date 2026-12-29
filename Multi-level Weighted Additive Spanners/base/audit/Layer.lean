import MLWAS
namespace Layer
open MLWAS Finset
open scoped Classical
noncomputable section
variable {l : ℕ}

abbrev P (l : ℕ) := Fin (l^2)
abbrev T (l : ℕ) := Fin (4*l^3)
abbrev C (l : ℕ) := P l ⊕ P l ⊕ P l ⊕ (Fin l × Fin l)
abbrev V (l : ℕ) := Option (C l × T l)
abbrev X (l : ℕ) := P l × T l
abbrev B (l : ℕ) := Fin l × T l
abbrev J (l : ℕ) := X l × P l × Fin l

def src (x : X l) : V l := some (.inl x.1,x.2)
def dst (x : X l) : V l := some (.inr (.inl x.1),x.2)
def port (p : P l) (a : T l) : V l := some (.inr (.inr (.inl p)),a)
def row (r : Fin l) (b : B l) : V l := some (.inr (.inr (.inr (r,b.1))),b.2)

def level : V l → ℕ
  | none => 2*l
  | some (.inl _,_) => 0
  | some (.inr (.inl _),_) => 4*l
  | some (.inr (.inr (.inl _)),a) => l + a.val % l
  | some (.inr (.inr (.inr (r,_))),_) => 3*l + r.val

def thick (x y : V l) :=
  if min (level x) (level y) < 2*l then l else 1

def gap (a b : ℕ) := (a-b)+(b-a)
theorem gap_comm (a b : ℕ) : gap a b = gap b a := by unfold gap; omega
def wei : Sym2 (V l) → ℕ := Sym2.lift ⟨fun x y =>
  max (thick x y) (gap (level x) (level y)),by
    intro x y; dsimp only [thick]; rw [min_comm,gap_comm]⟩

def graph (l : ℕ) : Graph (V l) where
  E := ((univ : Finset (V l × V l)).image fun q => s(q.1,q.2)).filter fun e => ¬ e.IsDiag ∧ 1 ≤ wei e ∧ wei e ≤ 2*l
  w := wei
  W := 2*l
  loopless _ := by simp
  bounds _ h := (mem_filter.mp h).2.2

theorem valueW (x y : V l) :
    (graph l).w s(x,y) = max (thick x y) (gap (level x) (level y)) := rfl

theorem has {x y : V l} (ne : x ≠ y) (p : 1 ≤ (graph l).w s(x,y))
    (b : (graph l).w s(x,y) ≤ 2*l) : s(x,y) ∈ (graph l).E :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩,by simpa using ne,p,b⟩

theorem lipschitz {x y : V l} {d : ℕ} {H : Edges (V l)}
    (w : Walk (graph l) H x y d) : level y ≤ level x + d := by
  induction w with
  | nil => simp
  | @cons a b z d e w ih =>
    rw [valueW,gap]
    omega

theorem spoke (hl : 2 ≤ l) (u : C l × T l) : s(none,some u) ∈ (graph l).E := by
  have bound : level (some u) ≤ 4*l := by
    rcases u with ⟨a,t⟩
    rcases a with _|(_|(_|⟨r,_⟩))
    · exact Nat.zero_le _
    · exact le_rfl
    · change l + t.val % l ≤ _
      have := Nat.mod_lt t.val (by omega : 0 < l)
      omega
    · change 3*l+r.val ≤ _
      omega
  have eq : level (none : V l) = 2*l := rfl
  apply has (by simp) <;> rw [valueW,gap] <;> unfold thick <;> split <;> omega

def block (c : C l) : Finset (V l) := univ.image fun t => some (c,t)
def family (l : ℕ) := (univ : Finset (C l)).image block
def blank (H : Edges (V l)) := ∀ x : X l, ∀ p t, s(src x,port p t) ∉ H

theorem phase_aux (hl : 2 ≤ l) (U : Finset (V l)) (A : Finset (C l))
    (rem : ∀ c t, some (c,t) ∈ U ↔ c ∈ A) :
    ∃ H, Phase (graph l) (4*l^3) U (A.image block) H ∧ blank H := by
  induction A using Finset.induction_on generalizing U with
  | empty =>
    have sub : U ⊆ {none} := by
      rintro (_|⟨c,t⟩) m
      · exact mem_singleton_self _
      simp [rem] at m
    have n : ∀ x, (nbr (graph l) U x).card < 4*l^3 := by
      intro x
      have := (card_filter_le U (fun y => s(x,y) ∈ (graph l).E)).trans (card_le_card sub)
      rw [card_singleton] at this
      have b : 1 < 4*l^3 := by have := Nat.pow_le_pow_left hl 3; omega
      exact this.trans_lt b
    rw [image_empty]
    refine ⟨_,.stop _ n,?_⟩
    intro x p t he
    obtain ⟨a,_,m⟩ := mem_biUnion.mp he
    obtain ⟨b,h,e⟩ := mem_image.mp m
    obtain rfl := mem_singleton.mp (sub (mem_filter.mp h).1)
    simp [src,port] at e
  | @insert c A nc ih =>
    have nb : block c ⊆ nbr (graph l) U none := by
      intro z hz
      obtain ⟨t,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨(rem c t).mpr (mem_insert_self ..),spoke hl _⟩
    have ct : (block c).card = 4*l^3 := by
      rw [block,card_image_of_injective _ (by intro a b h; simpa using h)]
      simp [T]
    have u : ∀ d t, some (d,t) ∈ U \ block c ↔ d ∈ A := by
      intro d t
      by_cases h : d = c
      · subst d; simp [block,nc]
      simp [block,rem,h,Ne.symm h]
    obtain ⟨H,r,b⟩ := ih _ u
    rw [image_insert]
    refine ⟨_,.step none nb ct r,?_⟩
    intro x p t he
    obtain ⟨a,ha,m⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_right (b x p t))
    obtain ⟨v,hv,e⟩ := mem_image.mp m
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    rcases mem_insert.mp ha with rfl|ha
    · simp [src,port] at e
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    simp [src,port] at e
    grind

theorem phase (hl : 2 ≤ l) :
    ∃ H, Phase (graph l) (4*l^3) univ (family l) H ∧ blank H :=
  phase_aux hl univ univ (by simp)

end
end Layer

