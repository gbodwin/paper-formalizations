import MatchingBlocks
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}

open Offline
theorem idxLt {ps : List P} {x : P} (i : x∈ps) : ps.idxOf x<ps.length := List.idxOf_lt_length_iff.mpr i

/-- Clear the denominator d(d+1) of the exponents in Corollary 41.
The hypothesis for p < n² is the external reachability preserver bound. -/
theorem corollary41 {d K : Nat} (hd : 0<d) (hk : 0<K) (hn : 0<n) (hp : 0<p)
    (opt : Opt n p T)
    (external : p<n*n → ∀ r, Value n p r →
      n^(2*d)*p^((d-1)*(d+1)) ≤ (K*r)^(d*(d+1))) :
    n^(2*d)*p^((d-1)*(d+1)) ≤ (K*(3*T))^(d*(d+1)) := by
  by_cases fit : p<n*n
  · have nn : 2≤n := by
      by_cases h : n=1
      · subst n; simp at fit;omega
      omega
    obtain ⟨r,v⟩ := existsValue n p
    have b := (theorem37 nn hp (Nat.le_of_lt fit) v opt).2.2.2
    exact Nat.le_trans (external fit _ v) (Nat.pow_le_pow_left (Nat.mul_le_mul_left K b) _)
  have a : n^2≤p := by rw [Nat.pow_two];omega
  have b := (Origin.sizes hn hp opt).2
  have c := Nat.mul_le_mul_right (3*T) hk
  rw [Nat.one_mul] at c
  have uv := Nat.mul_le_mul_right (d+1) (show d-1+1≤d by omega)
  rw [Nat.add_mul,Nat.one_mul] at uv
  rw [Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a d))
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right hp (by omega : d+(d-1)*(d+1)≤d*(d+1)))
    (Nat.pow_le_pow_left (by omega) _)

theorem threshold {K : Nat} (hn : 2≤n) (opt : Opt n p T) (range : p≤K*M n) :
    T≤(27+2*K)*M n := by
  obtain ⟨_,_,_,_,_,_,_,d,_,_,a,rfl,rfl,rfl⟩ := opt.1
  have j := Fan.rowBound d (weak a 3) (by decide)
  have := factor hn
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

/-- Prepare the three small lists without independent sampling.
This retains a constant fraction even when the endpoints have skewed degrees. -/
theorem shrink (hn : 40≤n) :
    ∃ (X : Type) (t : List X) (f g h : X → Nat), Graph (n/20) t f g h ∧
      (∃ cut≤n/40, ∀ i∈t, f i<cut ∧ cut≤g i) ∧ M n ≤ 512000*t.length := by
  obtain ⟨X,t,f,g,h,eq,d⟩ := (spec n).1
  obtain ⟨_,u,x,y,_,len,q,_⟩ := orient d
  have tr := fan q
  have size : (List.range n).length≤80*(n/40) := by rw [List.length_range];omega
  obtain ⟨L,R,l,hl,hr,z,i,j,large⟩ := twoBlocks tr size
  obtain ⟨B,w,hb,v,c,big⟩ := pickBlock (u:=h) (fun _ a => (tr.mem _ (z.subset a)).2.2)
    (show (List.range n).length≤40*(n/20) by rw [List.length_range];omega)
  have result := embed tr (v.trans z) (fun _ a => i _ (v.subset a))
    (fun _ a => j _ (v.subset a)) c (n:=n/20) (by omega) hb
  -- Endpoints use disjoint intervals with boundary L.length, which may be smaller.
  refine ⟨X,w,_,_,_,result,⟨L.length,hl,?_⟩,by omega⟩
  intro e m
  have := idxLt (i _ (v.subset m))
  exact ⟨this,Nat.le_add_right _ _⟩
end Bridge.Clean.Matching
