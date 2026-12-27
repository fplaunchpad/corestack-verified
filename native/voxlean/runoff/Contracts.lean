import VoxContract
import DayRunoff
vox_contract scs [2000000, 10000000]
  fits (fun p s hp _ => Nat.lt_of_le_of_lt (scs_le p s) (by omega))
  using scs_le, scs_holds_all, scs_holds_nothing
