import SubsetFT.Sandwich
namespace SubsetFT.Draw
open Select Review Reduction Lottery
variable {n k C : Nat} {G : Rel n} {S : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

def caught (G : Rel n) (w : Cost n A) (S : Hit.V n) (k : Nat)
    (e : Fin n × Fin n) (W : Hit.V n) :=
  W.length ≤ 6*S.length ∧
    ∀ D, ShortStore G w (S ++ W) k D → e ∈ D ++ D.map Prod.swap

theorem perEdge (pos : Positive G w) (pm : 0 < S.length) (le : S.length ≤ n)
    (lim : k ≤ n) (budget : n ≤ 28*(S.length*k))
    (e : Fin n × Fin n) (he : Full G w S e.1 e.2) :
    n^n ≤ 1682*chance n S.length (population n) (caught G w S k e) := by
  obtain ⟨X,Y,nx,lx,ny,ly,cap⟩ := bracket pos lim he
  apply Nat.le_trans (twoHits pm le budget nx lx ny ly)
  apply Nat.mul_le_mul_left
  apply Lottery.mono
  intro W _
  apply bit_le
  rintro ⟨hit,sz⟩
  obtain ⟨x,hx,mx⟩ := hit X (by simp)
  obtain ⟨y,hy,my⟩ := hit Y (by simp)
  exact ⟨sz,fun D => cap _ D (fun _ a => List.mem_append_left _ a)
    ⟨x,List.mem_append_right _ hx,mx⟩ ⟨y,List.mem_append_right _ hy,my⟩⟩

omit [Scale A] in
theorem sampledSize (short : ∀ U : Hit.V n, U.Nodup →
      AtMost false (ShortUnion G w U) (C*n*U.length))
    (small : 14*(S.length*k) ≤ n) (E : Edges n) (nd : E.Nodup) (W : Hit.V n)
    [∀ e W, Decidable (caught G w S k e W)] :
    (E.filter fun e => decide (caught G w S k e W)).length ≤ 14*(C*n*S.length) := by
  by_cases big : 6*S.length < W.length
  · have eq : (fun e => decide (caught G w S k e W)) = fun _ => false := by
      funext e;simp [caught,Nat.not_le_of_lt big]
    rw [eq,show E.filter (fun _ => false) = [] from List.eq_nil_iff_forall_not_mem.mpr (by simp)]
    exact Nat.zero_le _
  obtain ⟨V,nv,m⟩ := prune (fun _ => True) (S++W)
  have lv : V.length ≤ 7*S.length := by
    have := nv.length_le_of_subset (l₂:=S++W) (fun _ h => ((m _).mp h).1)
    rw [List.length_append] at this
    omega
  obtain ⟨D,cd,ld⟩ := short V nv
  have ok : ShortStore G w (S++W) k D := by
    intro s t hs ht f hf l r z i j edge
    have hv : 0 < V.length := List.length_pos_of_mem ((m s).mpr ⟨hs,trivial⟩)
    have bound : l.length ≤ n/V.length := by
      apply (Nat.le_div_iff_mul_le hv).mpr
      apply Nat.le_trans (Nat.mul_le_mul z lv)
      rw [Nat.mul_comm, Nat.mul_assoc, Nat.mul_add]
      omega
    exact (cd (u := i) (v := j) ⟨s,t,f,l,(m s).mpr ⟨hs,trivial⟩,(m t).mpr ⟨ht,trivial⟩,
      hf,r,bound,edge⟩).imp id (fun h => h.2)
  have cap := Nat.le_trans ld (Nat.mul_le_mul_left (C*n) lv)
  rw [Nat.mul_left_comm (C*n) 7] at cap
  apply Nat.le_trans _ (show (D ++ D.map Prod.swap).length ≤ 14*(C*n*S.length) by simp;omega)
  apply (nd.sublist List.filter_sublist).length_le_of_subset
  intro e he
  exact (of_decide_eq_true (List.mem_filter.mp he).2).2 D ok

/-- Claim 16 by sampling once with exactly the stated probability.
The only short-union input is on the same graph with the same costs.
The result bounds all selected routes, even in the presence of ties. -/
theorem random16 (pos : Positive G w) (C : Nat)
    (short : ∀ U : Hit.V n, U.Nodup → AtMost false (ShortUnion G w U) (C*n*U.length))
    (S : Hit.V n) :
    AtMost false (Full G w S) ((23548*C+14)*n*S.length) := by
  classical
  by_cases empty : S.length = 0
  · have := List.eq_nil_of_length_eq_zero empty
    subst S
    exact ⟨[],by simp [Covers,Full],Nat.zero_le _⟩
  by_cases dense : n ≤ 14*S.length
  · refine ⟨cross (List.finRange n) (List.finRange n),
      fun _ _ _ => .inl (cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩),?_⟩
    rw [cross_len,List.length_finRange,Nat.mul_right_comm (23548*C+14)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans dense (Nat.mul_le_mul_right _ (by omega)))
  have hn : 0 < n := by omega
  let k := n/(14*S.length)
  have pk : 0 < k := (Nat.le_div_iff_mul_le (by omega : 0 < 14*S.length)).mpr (by omega)
  have sm : 14*(S.length*k) ≤ n := by
    rw [← Nat.mul_assoc];exact Nat.mul_div_le _ _
  have budget : n ≤ 28*(S.length*k) := by
    have e : n < (k+1)*(14*S.length) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 14*S.length)).mp (Nat.lt_succ_self k)
    have h := Nat.mul_le_mul_left S.length (show k+1 ≤ 2*k by omega)
    rw [Nat.mul_left_comm S.length 2] at h
    rw [Nat.mul_comm,Nat.mul_assoc] at e
    omega
  let E := (cross (List.finRange n) (List.finRange n)).filter
    (fun e => decide (Full G w S e.1 e.2))
  have nd : E.Nodup := (Slope.pairs (List.nodup_finRange _) (List.nodup_finRange _)).sublist
    List.filter_sublist
  have le : S.length ≤ n := by omega
  have count := average le hn E (caught G w S k)
    (fun e h => perEdge pos (by omega) le (Nat.div_le_self _ _) budget e
      (of_decide_eq_true (List.mem_filter.mp h).2)) _ (fun W => sampledSize short sm E nd W)
  refine ⟨E,fun i j e => .inl (List.mem_filter.mpr ⟨cross_mem.mpr
    ⟨List.mem_finRange _,List.mem_finRange _⟩,decide_eq_true e⟩),?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 23548,Nat.mul_assoc 23548]
  omega
end SubsetFT.Draw
