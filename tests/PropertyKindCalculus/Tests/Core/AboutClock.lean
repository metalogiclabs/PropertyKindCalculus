module
public import PropertyKindCalculus.Paradigm.ClockedTime

public section
namespace PropertyKindCalculus.Tests.AboutClock
open Paradigm.Clocked

variable {a b : Frame}

#guard_msgs (error) in
#check fun (c h : Quantity timestamp Int) => IccQ.about c h

#guard_msgs (error) in
#check fun (c h : ClockedTime a Int) => c.about h

#guard_msgs (error) in
#check fun (c : ClockedTime a Int) (h : Duration Int) (x : ClockedTime b Int) => (c.about h).Mem x

end PropertyKindCalculus.Tests.AboutClock
