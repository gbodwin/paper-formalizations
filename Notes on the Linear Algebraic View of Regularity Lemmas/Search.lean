import Projection
namespace Sketch
open Notes
variable {m n : ℕ}
def masks (m : ℕ) := (List.finRange m).sublists.map List.toFinset
def qbox (S : Finset (Fin m)) (T : Finset (Fin n)) : Q m n :=
  Matrix.of fun x y => if x ∈ S ∧ y ∈ T then 1 else 0
def rects (m n : ℕ) := ((masks m) ×ˢ (masks n)).map fun p => qbox p.1 p.2
def tuples (m n : ℕ) : ℕ → List (List (Q m n))
  | 0 => [[]]
  | k+1 => ((rects m n) ×ˢ (tuples m n k)).map fun p => p.1::p.2
def price (m n k : ℕ) := (2^m * 2^n : ℕ)^k

theorem mem_masks (S : Finset (Fin m)) : S ∈ masks m := by
  exact List.mem_map.mpr ⟨(List.finRange m).filter (fun i => decide (i ∈ S)),
    List.mem_sublists.mpr List.filter_sublist, by ext; simp⟩

theorem mem_rects {D : Q m n} : D ∈ rects m n ↔ ∃ S T, D = qbox S T := by
  constructor
  · intro h
    obtain ⟨⟨S,T⟩,_,rfl⟩ := List.mem_map.mp h
    exact ⟨S,T,rfl⟩
  · rintro ⟨S,T,rfl⟩
    exact List.mem_map.mpr ⟨(S,T),List.mem_product.mpr ⟨mem_masks _,mem_masks _⟩,rfl⟩

theorem count (m n k : ℕ) : (tuples m n k).length = price m n k := by
  unfold price
  induction k with
  | zero => simp [tuples]
  | succ k ih => simp [tuples,ih,rects,masks,List.length_product,List.length_sublists,pow_succ,mul_comm]

theorem mem_tuples {k : ℕ} {L : List (Q m n)} :
    L ∈ tuples m n k ↔ L.length = k ∧ ∀ D ∈ L, D ∈ rects m n := by
  induction k generalizing L with
  | zero => cases L <;> simp [tuples]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨⟨D,L⟩,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨hd,hl⟩ := List.mem_product.mp hm
      obtain ⟨h1,h2⟩ := ih.mp hl
      exact ⟨by simp [h1],List.forall_mem_cons.mpr ⟨hd,h2⟩⟩
    · cases L with
      | nil => simp
      | cons D L =>
        rintro ⟨h1,h2⟩
        obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp h2
        exact List.mem_map.mpr ⟨(D,L),List.mem_product.mpr
          ⟨hd,ih.mpr ⟨by simpa using h1,hl⟩⟩,rfl⟩

theorem append {i j : ℕ} {L M : List (Q m n)}
    (hl : L ∈ tuples m n i) (hm : M ∈ tuples m n j) : L ++ M ∈ tuples m n (i+j) := by
  obtain ⟨h1,h2⟩ := mem_tuples.mp hl
  obtain ⟨h3,h4⟩ := mem_tuples.mp hm
  exact mem_tuples.mpr ⟨by simp [h1,h3],fun D h => (List.mem_append.mp h).elim (h2 D) (h4 D)⟩

theorem padding (m n k : ℕ) : ∃ L, L ∈ tuples m n k := by
  apply List.exists_mem_of_ne_nil
  intro he
  have h := count m n k
  rw [he,List.length_nil] at h
  exact (show 0 < price m n k by unfold price; positivity).ne h

theorem embed_box (S : Finset (Fin m)) (T : Finset (Fin n)) :
    embed (qbox S T) = box S T := by
  ext; simp [embed,qbox,box,apply_ite Rat.cast]

theorem fit_cost (A : Q m n) {k : ℕ} {L : List (Q m n)} (h : L ∈ tuples m n k) :
    Cut k (embed (fit A k L)) := by
  classical
  let s := (L.map embed).toFinset
  have hm : embed (fit A k L) ∈ Submodule.span ℝ (s : Set (R m n)) :=
    fit_mem A _ k L fun D hd => Submodule.subset_span (List.mem_toFinset.mpr (List.mem_map_of_mem hd))
  obtain ⟨f,_,hf⟩ := Submodule.mem_span_finset.mp hm
  rw [← hf]
  refine Cost.mono (i := s.card) (by simpa [s,(mem_tuples.mp h).1] using List.toFinset_card_le (L.map embed)) (cost_sum _ s (fun a => f a • a) ?_)
  intro a ha
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨S,T,rfl⟩ := mem_rects.mp ((mem_tuples.mp h).2 D hd)
  rw [embed_box]
  exact cut_one _ _ _

theorem covers {k : ℕ} {M : R m n} (h : Cut k M) : ∃ L ∈ tuples m n k,
    ∀ Z : R m n, (∀ D ∈ L, (g m n).dot Z (embed D) = 0) → (g m n).dot Z M = 0 := by
  induction h with
  | zero k =>
    obtain ⟨L,hL⟩ := padding m n k
    exact ⟨L,hL,fun Z _ => by rw [Geometry.comm,Geometry.zero_left]⟩
  | one ha r =>
    obtain ⟨S,T,rfl⟩ := ha
    refine ⟨[qbox S T],mem_tuples.mpr ⟨rfl,List.forall_mem_cons.mpr
      ⟨mem_rects.mpr ⟨S,T,rfl⟩,by simp⟩⟩,?_⟩
    intro Z hz
    have hd := hz (qbox S T) (by simp)
    rw [embed_box] at hd
    rw [Geometry.comm,Geometry.scale,Geometry.comm,hd,mul_zero]
  | add _ _ ih ij =>
    obtain ⟨L,hL,h1⟩ := ih
    obtain ⟨M,hM,h2⟩ := ij
    refine ⟨_,append hL hM,?_⟩
    intro Z hz
    have ha := h1 Z fun D hd => hz D (List.mem_append_left _ hd)
    have hb := h2 Z fun D hd => hz D (List.mem_append_right _ hd)
    rw [Geometry.comm,Geometry.add,Geometry.comm _ _ Z,ha,Geometry.comm _ _ Z,hb,zero_add]
  | @mono i j _ hij _ ih =>
    obtain ⟨L,hL,h1⟩ := ih
    obtain ⟨M,hM⟩ := padding m n (j-i)
    have ha := append hL hM
    rw [Nat.add_sub_of_le hij] at ha
    exact ⟨_,ha,fun Z hz => h1 Z fun D hd => hz D (List.mem_append_left _ hd)⟩

/-- One candidate evaluation for each tuple. Ties keep the incumbent. -/
def scan (A : Q m n) (k : ℕ) : List (List (Q m n)) → Q m n → ℕ → Q m n × ℕ
  | [], B, c => (B,c)
  | L::Ls, B, c =>
    let P := fit A k L
    scan A k Ls (if dot B B < dot P P then P else B) (c+1)

def oracle (A : Q m n) (k : ℕ) := scan A k (tuples m n k) 0 0

theorem scan_spec (A : Q m n) (k : ℕ) (Ls : List (List (Q m n))) (B : Q m n) (c : ℕ) :
    let v := scan A k Ls B c
    v.2 = c + Ls.length ∧ (v.1 = B ∨ ∃ L ∈ Ls, v.1 = fit A k L) ∧
      dot B B ≤ dot v.1 v.1 ∧ ∀ L ∈ Ls, dot (fit A k L) (fit A k L) ≤ dot v.1 v.1 := by
  induction Ls generalizing B c with
  | nil => simp [scan]
  | cons L Ls ih =>
    let P := fit A k L
    let N := if dot B B < dot P P then P else B
    have hn : (N = B ∨ N = P) ∧ dot B B ≤ dot N N ∧ dot P P ≤ dot N N := by
      unfold N
      split
      · next h => exact ⟨.inr rfl,h.le,le_rfl⟩
      · next h => exact ⟨.inl rfl,le_rfl,le_of_not_gt h⟩
    obtain ⟨hc,hm,hb,hl⟩ := ih N (c+1)
    rw [scan]
    refine ⟨hc.trans (by rw [List.length_cons]; omega),?_,hn.2.1.trans hb,
      List.forall_mem_cons.mpr ⟨hn.2.2.trans hb,hl⟩⟩
    rcases hm with h | ⟨M,hM,h⟩
    · rcases hn.1 with hn | hn
      · exact .inl (h.trans hn)
      · exact .inr ⟨L,by simp,h.trans hn⟩
    · exact .inr ⟨M,List.mem_cons_of_mem _ hM,h⟩

theorem oracle_spec (A : Q m n) (k : ℕ) :
    let P := embed (oracle A k).1
    (oracle A k).2 = price m n k ∧ Cut k P ∧ (g m n).dot (embed A) P = (g m n).dot P P ∧
      topCut k (embed A) = F P := by
  let P := embed (oracle A k).1
  obtain ⟨hc,hm,_,hl⟩ := scan_spec A k (tuples m n k) 0 0
  have hp : Cut k P ∧ (g m n).dot (embed A) P = (g m n).dot P P := by
    unfold P oracle
    rcases hm with h | ⟨L,hL,h⟩
    · rw [h,embed_zero]
      exact ⟨.zero _,by rw [Geometry.comm,Geometry.zero_left,Geometry.zero_left]⟩
    · rw [h]
      exact ⟨fit_cost A hL,fit_orth A k L (mem_tuples.mp hL).1.le⟩
  refine ⟨hc.trans (by rw [zero_add,count]),hp.1,hp.2,le_antisymm ?_ ?_⟩
  · apply csSup_le ⟨_,Geometry.zero_mem _ _ _ _⟩
    rintro _ ⟨M,hM,he,rfl⟩
    obtain ⟨L,hL,h⟩ := covers hM
    let D := embed (fit A k L)
    have hz : (g m n).dot (embed A - D) M = 0 :=
      h _ (fit_perp A k L (mem_tuples.mp hL).1.le)
    rw [Geometry.sub,he] at hz
    have hn := (g m n).nn (D-M)
    rw [Geometry.sub,Geometry.comm _ D,Geometry.comm _ M,
        Geometry.sub,Geometry.sub,Geometry.comm _ M D] at hn
    apply Real.sqrt_le_sqrt
    have hh := Rat.cast_le (K := ℝ) |>.mpr (hl L hL)
    rw [dot_cast,dot_cast] at hh
    exact le_trans (show (g m n).dot M M ≤ (g m n).dot D D by linarith) hh
  · exact le_csSup (Geometry.bounded _ _ _ _) ⟨P,hp.1,hp.2,rfl⟩
end Sketch
