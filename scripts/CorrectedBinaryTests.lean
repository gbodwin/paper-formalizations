import LightEFTSpanners.CorrectedBinaryVote
open LightEFTSpanners.Raw Binary

#guard (euclid 16 144 89).1 == 1
#guard (euclid 16 0 31).1 == 31
#guard (plus 4 (encode (1/3)) (encode (-1/2))).1 == (-1,6)
#guard (plus 4 (encode (1/3)) (encode (-1/3))).1 == (0,1)
#guard (times 4 (encode (3/4)) (encode (2/9))).1 == (1,6)
#guard compareLE (encode (-7/10)) (encode (1/16))

def noneSet : Finset (Key 3) := ∅
def first : Finset (Key 3) := {s(0,1)}
def second : Finset (Key 3) := {s(1,2)}
def costs := weights (fun e : Key 3 => if e = s(0,2) then 1 else 1/2)

def attempt (q e s : Finset (Key 3)) (t : ℚ) :=
  check (width 3 4) (flags q) (flags e) (flags first) (flags s) costs 0 2 (encode t)

#guard (attempt first second second 1).1
#guard !(attempt first second second (99/100)).1
#guard !(attempt first second noneSet 1).1
#guard !(attempt second second second 1).1
#guard !(attempt first noneSet second 1).1

def outcome (miss hit : ℕ) :=
  vote (width 3 4) (flags first) (flags second) (flags first) costs 0 2 (encode 1) (miss+hit)
    (List.replicate miss (flags noneSet) ++ List.replicate hit (flags second))

#guard !(outcome 0 0).1
#guard (outcome 1 7).1
#guard !(outcome 1 8).1
#guard (outcome 2 7).1
#guard (outcome 1 7).2 == voteSlots 3 8 * arithmeticFee (width 3 4)
