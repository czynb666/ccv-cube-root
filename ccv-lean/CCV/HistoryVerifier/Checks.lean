import CCV.HistoryVerifier.Enumerate
import CCV.HistoryVerifier.MixedRead
import CCV.HistoryVerifier.ClockChecks

namespace CCV.HistoryVerifier.Checks
open Replay Schedule

private abbrev two : Machine where
  tapes := 2
  states := 2
  width := 1
  start := 0
  blank _ := false
  halt q := q == 1
  delta _ _ _ := ⟨1, .right, fun i => if i == 0 then .right else .stay,
    fun i => some (fun _ => i == 0)⟩

private def good := trueRow two [true] 3

-- The second tape explicitly writes the blank symbol. Replacing the
-- write by no action would preserve the tape but must still be caught.
private def missing (t : Nat) : Row two :=
  if t = 0 then { good t with write := fun i => if i == 1 then none else (good t).write i }
  else good t

private def after (t : Nat) : Row two :=
  if t = 2 then { good t with inputHead := 2 } else good t

#guard check [true] good 3
#guard !check [true] missing 3
#guard !check [true] after 3
#guard !check [true] (fun t => { good t with inputHead := 1 }) 3
#guard cell good 3 0 0 0
#guard !cell good 3 0 1 0
#guard !cell good 3 1 0 0
#guard (lastWrite good 3 0 0).map Prod.fst == some 0
#guard (lastWrite good 3 1 0).map Prod.fst == some 0

private def row : Raw two 2 := fun j k => some (j.val == 3 && k.val == 0)

#guard valid (unpack row (fun _ => some false))
#guard !valid (unpack row (fun _ => none))
#guard !valid (unpack (M := two) (W := 2) (fun _ _ => none) (fun _ => some true))
#guard !valid (unpack (M := two) (W := 2) (fun j _ => some (j.val == 0)) (fun _ => some true))

private def sampleOut : Nat → Option (Model.Val 3)
  | 0 => some (.bit false)
  | 1 => some (.plane (.atom 2))
  | _ => none

private def store : Model.Store (Model.Val 3) :=
  { (Model.Store.empty : Model.Store (Model.Val 3)) with out := sampleOut }

#guard Mixed.archive 1 store 0 == some false
#guard Mixed.archive 1 store 2 == none
#guard Mixed.archive 1 store 6 == none
#guard Mixed.archive 1 store 11 == some true
#guard Mixed.archive 1 store 10 == some false
#guard Mixed.archive 1 store 12 == none

-- Tiny real Boot program: the empty address denotes input zero, which
-- is the validity flag. The supplier serves zero schedule words, and
-- makes the flag depend on the first witness bit after the input [1].
private def startRead : Gen := ⟨1, 0, fun _ _ _ _ _ => .finish .inp⟩
private def tiny : Device := ⟨startRead, startRead, [], 0, 0, 1, .binary⟩

private def staticGen : Gen where
  states := 5
  first := 0
  table s _ h a _ := match s.val, a with
    | 0, some false => .go 1 .next .pop .keep
    | 1, _ => .go 2 .next .keep .keep
    | 2, _ => .go 3 .next .keep .keep
    | 3, some _ => .go 3 .stay .pop .keep
    | 3, none => .finish (.lit (h.getD false))
    | _, some _ => .go 4 .stay .pop .keep
    | _, none => .finish (.lit false)

private abbrev frozen : Machine :=
  ⟨1, 1, 1, 0, fun _ => true, fun _ => true, fun _ _ _ => ⟨0,.stay,fun _ => .stay,fun _ => none⟩⟩

private abbrev sample (p : Nat) : Instance := ⟨frozen, staticGen, tiny, [true], 1, p, 0⟩

/-- Test harness only. `none` denotes a test timeout, not a rejection. -/
private def probe (p : Prog (Option Bool)) : Nat → p.Cfg → Option (Option Bool)
  | 0, _ => none
  | n+1, s => match p.step s with
    | none => p.read s
    | some t => probe p n t

private def observe (p : Prog (Option Bool)) := probe p 500000 p.start

#guard observe ((sample 1).trial [false] 1 (.work 0 0 0)) == some none
#guard observe ((sample 1).trial [true] 1 (.work 0 0 0)) == some (some true)
#guard observe ((sample 1).search 1 (.work 0 0 0)) == some (some true)
#guard observe ((sample 1).search 1 (.writes 0)) == some (some false)
#guard observe ((sample 0).search 0 (.work 0 0 0)) == some none

-- A second end-to-end test: write one on a blank, then *do not write*
-- when the next step reads back the one. The only set schedule bit is
-- (time 0, write-enable column 3, low bit); the named port is zero.
private abbrev writer : Machine where
  tapes := 1
  states := 1
  width := 1
  start := 0
  blank _ := false
  halt _ := false
  delta _ _ v := ⟨0, .stay, fun _ => .stay, fun _ =>
    if v 0 0 then none else some (fun _ => true)⟩

private def wanted := [true,false,false,false,false,true,true,false,false,false,false]

private def issue : Gen where
  states := 14
  first := 0
  table s _ _ a _ := match a with
    | none => .finish (.lit (s.val == wanted.length || s.val == 12))
    | some b =>
      if (s.val == 0 && !b) || s.val == 12 then .go 12 .stay .pop .keep
      else if h : s.val+1 < 14 then
        if wanted[s.val]? == some b then .go ⟨_,h⟩ .stay .pop .keep else .go 13 .stay .pop .keep
      else .go 13 .stay .pop .keep

private abbrev written : Instance :=
  ⟨writer, issue, { tiny with n := 1 }, [true,true], 2, 0, 0⟩

#guard observe (written.search 2 (.work 0 0 0)) == some (some true)
#guard observe (written.search 1 (.writes 0)) == some (some false)
#guard observe (written.search 0 (.work 0 0 0)) == some (some false)

end CCV.HistoryVerifier.Checks
