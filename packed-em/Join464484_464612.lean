import Split004
import Split005
open Buthe.StageTwo.SharedBand
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Join464484_464612
def values : List Rect := band_join_values% Split004.values Split005.values
theorem valid : PacketGood 1403746633297165895468425674752 1208925819614629174706176 10240000000000000000000000000000000000000000000000000000000000000000000000 48 458200 464484 128 values :=
  merge_good Split004.valid Split005.valid
#print axioms valid
end Join464484_464612
