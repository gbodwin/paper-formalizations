import Oracle.Split

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {X Y : Finset V} {r s t a b u v : V} {D : ℕ}

/-- Definition 6. Shortest walks are paths by Walk.isPath_of_length_eq_dist. -/
def Geodetic (G : SimpleGraph V) :=
  ∀ {x y} (p q : G.Walk x y), p.length = G.dist x y → q.length = G.dist x y → p = q

theorem along (geo : Geodetic G) (ha : Bet G r a v) (hb : Bet G r b v)
    (le : G.dist r a ≤ G.dist r b) : Bet G r a b := by
  obtain ⟨p,hp⟩ := hb.1.exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := hb.2.1.exists_walk_length_eq_dist
  obtain ⟨w,_,hw,aw⟩ := bet_path.mp ha
  have eq := geo w (p.append q) hw (by rw [Walk.length_append,hp,hq,hb.2.2])
  rw [eq,Walk.mem_support_append_iff] at aw
  rcases aw with h | h
  · exact bet_path.mpr ⟨p,p.isPath_of_length_eq_dist hp,hp,h⟩
  · have c := bet_path.mp (show Bet G b a v from
      bet_path.mpr ⟨q,q.isPath_of_length_eq_dist hq,hq,h⟩)
    have ba := bet_path.mpr c
    by_cases n : b = a
    · subst a; exact Bet.last hb.1
    have := (hb.insert ba).2.strict n
    omega

theorem uniqueLevel (geo : Geodetic G) (ha : Bet G r a v) (hb : Bet G r b v)
    (eq : G.dist r a = G.dist r b) : a = b := by
  by_contra n
  exact (along geo ha hb eq.le).strict n |>.ne eq

/-- Claim 30 corrected. The incoming parent arc at s is a possible exception. -/
theorem claim30 (geo : Geodetic G) (S : Star G r X) (hv : v ∈ X)
    (out : ¬Bet G r s v) (su : Bet G r s u) (e : G.Adj v u) :
    G.dist r v = G.dist r u ∨ (u = s ∧ Parent G r v s) := by
  have := dist_eq_one_iff_adj.mpr e
  have := dist_eq_one_iff_adj.mpr e.symm
  have := (S.reach hv).dist_triangle_left u
  have := (su.1.trans su.2.1).dist_triangle_left v
  rcases lt_trichotomy (G.dist r v) (G.dist r u) with lt|eq|gt
  · have vu := ((upward S hv lt).mp e).1
    by_cases n : u = s
    · subst u
      exact .inr ⟨rfl,e,by omega⟩
    have := su.strict (Ne.symm n)
    exact (out (along geo su vu (by omega))).elim
  · exact .inl eq
  · exact (out (su.join ⟨su.1.trans su.2.1,e.symm.reachable,by omega⟩).1).elim

theorem claim31 (geo : Geodetic G) (S : Star G r X) (hv : v ∈ X)
    (out : ¬Bet G r s v) (su : Bet G r s u) (e : G.Adj v u) :
    G.dist s v = G.dist s u + 1 := by
  have d := dist_eq_one_iff_adj.mpr e.symm
  rcases claim30 geo S hv out su e with eq|⟨eq,_⟩
  · have := su.1.dist_triangle_left v
    have := su.2.1.dist_triangle_left v
    have := su.2.2
    have n : G.dist r s + G.dist s v ≠ G.dist r v :=
      fun h => out ⟨su.1,su.2.1.trans e.symm.reachable,h⟩
    omega
  · subst u; simpa using d

theorem crossing (geo : Geodetic G) (S : Star G r X) (hv : v ∈ X)
    (out : ¬Bet G r s v) (su : Bet G r s u) (e : G.Adj v u) : Bet G s u v :=
  ⟨su.2.1,e.symm.reachable,by rw [dist_eq_one_iff_adj.mpr e.symm,claim31 geo S hv out su e]⟩

theorem claim32 (geo : Geodetic G) (S : Star G r X) (hv : v ∈ X)
    (out : ¬Bet G r s v) (sa : Bet G r s a) (sb : Bet G r s b)
    (ea : G.Adj v a) (eb : G.Adj v b) : a = b :=
  uniqueLevel geo (crossing geo S hv out sa ea) (crossing geo S hv out sb eb)
    (by have := claim31 geo S hv out sa ea; have := claim31 geo S hv out sb eb; omega)

/-- On any actual neighbor, the bit is exactly the subtree membership predicate. -/
theorem route (geo : Geodetic G) (S : Star G r X) (hv : v ∈ X)
    (out : ¬Bet G r s v) (su : Bet G r s u) (st : Bet G r s t) (e : G.Adj v u) :
    Bet G s t v ↔ Bet G s t u := by
  have h := crossing geo S hv out su e
  refine ⟨fun b => along geo b h ?_,fun b => (b.join h).1⟩
  have n : t ≠ v := by rintro rfl; contradiction
  have := b.strict n
  have := claim31 geo S hv out su e
  omega

/-- Integer potential. Within each dyadic range the linear term pays for a split. -/
def rank (k n : ℕ) := k * Nat.log 2 n + k * n / 2 ^ Nat.log 2 n

theorem rank_upper {n k : ℕ} (p : 0 < k) :
    rank k n < k * (Nat.log 2 n + 2) := by
  unfold rank
  rw [Nat.mul_add]
  apply Nat.add_lt_add_left
  apply (Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide))).mpr
  have := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (b := 2) (by decide) n) p
  rw [pow_succ] at this
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using this

theorem dropRank {m n k : ℕ} (p : 0 < k) (hn : 0 < n) (lt : m < n)
    (h : k*m + n ≤ k*n) : rank k m < rank k n := by
  have low := Nat.pow_log_le_self 2 hn.ne'
  have b : 0 < 2 ^ Nat.log 2 n := by exact Nat.pow_pos (by decide)
  have c := Nat.log_mono_right (b := 2) lt.le
  rcases c.eq_or_lt with e | e
  · unfold rank
    rw [e]
    apply Nat.add_lt_add_left
    apply Nat.succ_le_iff.mp
    apply (Nat.le_div_iff_mul_le b).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) low).trans h
  · have a : k ≤ k * n / 2 ^ Nat.log 2 n :=
      (Nat.le_div_iff_mul_le b).mpr (Nat.mul_le_mul_left _ low)
    apply (rank_upper (n := m) p).trans_le
    apply (Nat.mul_le_mul_left k (show Nat.log 2 m + 2 ≤ Nat.log 2 n + 1 by omega)).trans
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add_left a _


theorem Same.localBet (w : Same G H r X) (hu : u ∈ X) (su : Bet G r s u)
    (st : Bet G r s t) (ht : t ∈ X) : Bet G s t u ↔ Bet H s t u := by
  have hs := w.left.closed hu su
  exact ⟨fun b => ((w.anc _ hs _ ht).mp st).join
      ((w.anc _ ht _ hu).mp (su.insert b).1) |>.2,
    fun b => (st.join ((w.anc _ ht _ hu).mpr (((w.anc _ hs _ hu).mp su).insert b).1)).2⟩

def boundary (Y : Finset V) (v : V) (H : SimpleGraph V) (z : V) := z ∈ Y ∧ H.Adj v z

theorem search {P : SimpleGraph V → Prop}
    (S : Star G r X) (bd : Bound G D) (pos : 0 < D)
    (hv : v ∈ X) (ok : ∀ H, P H → Same G H r X ∧ Geodetic H ∧ ¬Bet H r s v)
    {k : ℕ} (Y : Finset V) (a : V) (A : Star G a Y) (sub : Y ⊆ desc G r X s)
    (below : ∀ z ∈ Y, Bet G s a z) (fuel : rank (3*D) Y.card ≤ k) :
    Learns P (boundary Y v) (2+k) := by
  induction k generalizing Y a P with
  | zero =>
    have y := card_pos.mpr (show Y.Nonempty from ⟨_,A.root⟩)
    have l : 3*D ≤ 3*D * Y.card / 2 ^ Nat.log 2 Y.card :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ y.ne'))
    unfold rank at fuel
    omega
  | succ k ih =>
    have start := A.root
    have y := card_pos.mpr (show Y.Nonempty from ⟨_,start⟩)
    by_cases sm : Y.card ≤ 1
    · have q := claim11 hv (mem_desc.mp (sub start)).1 (P := P) (fun H p => (ok H p).1) S
      apply (q.weaken (Nat.le_add_right _ _)).post
      intro H _ K _ eq
      funext z
      by_cases hz : z ∈ Y
      · have := card_le_one_iff.mp sm hz start
        subst z; simp [boundary,start,eq]
      · simp [boundary,hz]
    obtain ⟨t,ht,low,hi⟩ := lemma13 A bd pos
    let L := desc G a Y t
    let R := Y \ L
    have ls : L ⊆ Y := filter_subset _ _
    have le := card_le_card ls
    have lp := card_pos.mpr (show L.Nonempty from ⟨_,(claim17 A ht).root⟩)
    change Y.card ≤ 3*D*L.card at low
    change 3*L.card ≤ Y.card+2 at hi
    have lt : L.card < Y.card := by omega
    have dp : 0 < 3*D := by omega
    have ldrop := dropRank dp y lt (by nlinarith [Nat.mul_le_mul_left (3*D) (show 2*L.card ≤ Y.card by omega)])
    have rt : R.card = Y.card - L.card := card_sdiff_of_subset ls
    have rdrop := dropRank dp y (show R.card < Y.card by omega) (by
      have e : R.card + L.card = Y.card := by omega
      have := congrArg (fun n => 3*D*n) e
      rw [Nat.mul_add] at this
      omega)
    have ne : t ≠ a := by
      rintro rfl
      have h : Y ⊆ L := fun z hz => mem_desc.mpr ⟨hz,endpoint.mpr (A.reach hz)⟩
      exact lt.not_ge (card_le_card h)
    have side (H) (p : P H) (z) (hz : z ∈ Y) (e : H.Adj v z) :
        Bet H s t v ↔ z ∈ L := by
      obtain ⟨w,geo,out⟩ := ok H p
      obtain ⟨tz,st⟩ := mem_desc.mp (sub ht)
      obtain ⟨zx,sz⟩ := mem_desc.mp (sub hz)
      have hs := S.closed zx sz
      rw [route geo w.right hv out ((w.anc s hs z zx).mp sz)
        ((w.anc s hs t tz).mp st) e,← w.localBet zx sz st tz]
      exact ⟨fun b => mem_desc.mpr ⟨hz,((below t ht).join b).2⟩,
        fun h => ((below z hz).insert (mem_desc.mp h).2).1⟩
    have aux (Z : Finset V) (b : V) (sz : Z ⊆ Y) (star : Star G b Z)
        (bl : ∀ z ∈ Z, Bet G s b z) (f : rank (3*D) Z.card < rank (3*D) Y.card)
        (Q : SimpleGraph V → Prop) (qp : ∀ H, Q H → P H)
        (keep : ∀ H, Q H → ∀ z ∈ Y, H.Adj v z → z ∈ Z) :
        Learns Q (boundary Y v) (2+k) := by
      have q := ih (P := Q) (fun H h => ok H (qp H h)) Z b star (sz.trans sub) bl (by omega)
      have eq (H) (p : Q H) : boundary Y v H = boundary Z v H := by
        funext z
        exact propext ⟨fun h => ⟨keep H p z h.1 h.2,h.2⟩, fun h => ⟨sz h.1,h.2⟩⟩
      exact q.post fun H h K j e => (eq H h).trans (e.symm.trans (eq K j).symm)
    apply (one s t v).next (l := 2+k)
    intro J _
    by_cases ans : Bet J s t v
    · apply aux L t ls (claim17 A ht) _ ldrop _ (fun _ p => p.1)
      · exact fun H h z hz e => (side H h.1 z hz e).mp (h.2.symm ▸ ans)
      · exact fun z hz => ((below z (ls hz)).insert (mem_desc.mp hz).2).1
    · apply aux R a sdiff_subset (claim18 A ne) (fun z hz => below z (mem_sdiff.mp hz).1)
        rdrop _ (fun _ p => p.1)
      exact fun H h z hz e => mem_sdiff.mpr ⟨hz,fun q => ans (h.2 ▸ (side H h.1 z hz e).mpr q)⟩

theorem lemma33 (S : Star G r X) (bd : Bound G D) (pos : 0 < D)
    (hv : v ∈ X) (hs : s ∈ X) :
    Learns (fun H => Same G H r X ∧ Geodetic H ∧ ¬Bet H r s v)
      (boundary (desc G r X s) v) (2 + 3*D*(Nat.log 2 X.card+2)) := by
  apply search S bd pos hv (fun _ h => h) _ s (claim17 S hs) (Finset.Subset.refl _)
    (fun z hz => endpoint.mpr (mem_desc.mp hz).2.2.1)
  exact (rank_upper (by omega : 0 < 3*D)).le.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.log_mono_right (card_le_card (filter_subset _ _))) _))

end
end Oracle
