module
public import PropertyKindCalculus.Paradigm.ClockedTime

public section
namespace PropertyKindCalculus.Tests.AboutClock
open Paradigm.Clocked

/--
error: could not synthesize default value for parameter '_ratio' using tactics
---
error: Tactic `rfl` failed: Expected the goal to be a binary relation
Hint: Reflexivity tactics can only be used on goals of the form `x ~ x` or `R x x`
c h : Quantity timestamp Int
⊢ timestamp.IsRational
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (c h : Quantity timestamp Int) => IccQ.about c h

variable {a b : Frame}

/--
error: Application type mismatch: The argument
  x
has type
  ClockedTime b Int
but is expected to have type
  ClockedTime a Int
in the application
  (c.about h).Mem x
-/
#guard_msgs (error, drop info, whitespace := lax) in
#check fun (c : ClockedTime a Int) (h : Duration Int) (x : ClockedTime b Int) => (c.about h).Mem x

-- The same-kind constructor is still available for durations.
#check fun (c h : Duration Int) => IccQ.about c h

-- Both the centre and the test must move to the new clock.
example (o : ClockOffset a b Int) (c x : ClockedTime a Int) (h : Duration Int) :
    ((ClockedTime.convert o c).about h).Mem (ClockedTime.convert o x) ↔ (c.about h).Mem x :=
  ClockedTime.about_convert_int o c x h

end PropertyKindCalculus.Tests.AboutClock
