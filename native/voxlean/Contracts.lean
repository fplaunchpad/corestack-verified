import VoxContract
import Runoff
vox_contract runoff [2000000, 10000000]
  fits (fun p s hp _ => Nat.lt_of_le_of_lt (runoff_le p s) (by omega))
  using runoff_le, runoff_mono
