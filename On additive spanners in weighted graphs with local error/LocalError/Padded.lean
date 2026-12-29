import LocalError.Radix
import LocalError.MeterSeed

namespace LocalError.Meter
open DP Bits Bernoulli Ordered TwoDP
variable {n d k p : ℕ}

/-- Units for precomputing radices and the validation and degree scans. -/
def setup (n e p : ℕ) :=
  (e+1)^2 + 8*(n+1) + 2*(n+rows n) + blocks + repeats n p + 2*wordBits n p + 32

/-- A digit access uses four radix positions and one quotient or remainder. -/
def lookup (n p : ℕ) := 1+repeats n p+blocks+rows n+n+9

/-- One full seed scan, pair of destination lists, row headers, edge extraction and unions. -/
def frame (n s : ℕ) :=
  s + n^2 + 4*n + 2*n*((n+1)*n*(n+1) + n*(n*(n+1)+n+1) + n^2) + 5*(n+1)^2

def visits (n p : ℕ) := repeats n p*blocks
def tests (n p : ℕ) := visits n p*(6+(3*n+1)*(rows n+rows n))
def slots (n p : ℕ) := visits n p*(n*(n*(n*1*n)) + n*(n*(n*(n+1)*n)))

def seedProbes (L : Table n) :=
  (Finish.start (graph L) (List.finRange n) (weight L) ((fifth n)^2) (List.finRange n)).2

def charge (L : Table n) (p : ℕ) (o : Outcome n) (b : Bill) :=
  setup n L.length p + o.bits + 2*o.words + o.result.samples*lookup n p +
  (rounds n p*blocks)*frame n (seedProbes L) +
  o.result.slots*(1+n*(n+1)) + b.tests + b.terms

def allowance (n e p : ℕ) :=
  setup n e p + wordBits n p*(p+1) + 2*(p+1) + tests n p*lookup n p +
  visits n p*frame n (n*(n+2*(3*n)*n)) +
  slots n p*(1+n*(n+1)) + slots n p + 2*n*slots n p

theorem seed_bound (L : Table n) (hn : 0 < n) :
    let d := (fifth n)^2
    (Finish.start (graph L) (List.finRange n) (weight L) d (List.finRange n)).1 =
      seed (graph L) (List.finRange n) (weight L) d ∧
    seedProbes L ≤ n*(n+2*(3*n)*n) := by
  obtain ⟨h1,h2⟩ := Finish.start_meter (graph L) List.mem_finRange (List.nodup_finRange n)
    (weight L) ((fifth n)^2)
  rw [Fintype.card_fin] at h2
  have := (fifth_spec hn).2.1
  refine ⟨h1,h2.trans ?_⟩
  gcongr

theorem sample_bound (hd : d ≤ 3*n) :
    rounds n p*(blocks*limit n d) ≤ tests n p := by
  have hu := rows_bound (by omega : n ≤ 3*n) (6*d)
  have hv := rows_bound hd 6
  have hr := repeat_bound n p
  unfold tests visits limit
  rw [← Nat.mul_assoc,mul_one]
  gcongr

theorem scans_bound (hk : k ≤ n) :
    rounds n p*(blocks*scanLimit n k) ≤ slots n p := by
  have hr := repeat_bound n p
  have hu := Nat.sub_le n 1
  unfold slots visits scanLimit scans
  rw [← Nat.mul_assoc]
  gcongr

theorem bounded_cost (L : Table n) (hn : 0 < n) {o : Outcome n} {b : Bill}
    (ho : bounded (fifth n) (rounds n p) (p+1) o)
    (hb : Bill.ok (n-1) o.result.slots b) :
    charge L p o b ≤ allowance n L.length p := by
  obtain ⟨ho,he,hs,hc⟩ := ho
  have hd := (fifth_spec hn).2.1
  have hw := word_bound hd p
  have hv := repeat_bound n p
  have hl := (seed_bound L hn).2
  have h1 := hs.trans (sample_bound hd)
  have h2 := hc.trans (scans_bound (Nat.div_le_self _ _))
  have h3 := hb.1.trans h2
  have h4 := hb.2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) h3)
  have h5 := he.le.trans (Nat.mul_le_mul hw ho)
  unfold charge allowance frame visits
  gcongr
end LocalError.Meter
