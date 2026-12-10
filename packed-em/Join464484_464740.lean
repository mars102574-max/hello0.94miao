import Join464484_464612
import Join464612_464740
open Buthe.StageTwo.SharedBand
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Join464484_464740
def values : List Rect := band_join_values% Join464484_464612.values Join464612_464740.values
theorem valid : PacketGood 1403746633297165895468425674752 1208925819614629174706176 10240000000000000000000000000000000000000000000000000000000000000000000000 48 458200 464484 256 values :=
  merge_good Join464484_464612.valid Join464612_464740.valid
#print axioms valid
end Join464484_464740
