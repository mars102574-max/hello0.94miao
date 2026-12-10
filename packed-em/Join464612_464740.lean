import Split006
import Split007
open Buthe.StageTwo.SharedBand
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Join464612_464740
def values : List Rect := band_join_values% Split006.values Split007.values
theorem valid : PacketGood 1403746633297165895468425674752 1208925819614629174706176 10240000000000000000000000000000000000000000000000000000000000000000000000 48 458200 464612 128 values :=
  merge_good Split006.valid Split007.valid
#print axioms valid
end Join464612_464740
