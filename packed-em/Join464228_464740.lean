import Join464228_464484
import Join464484_464740
open Buthe.StageTwo.SharedBand
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Join464228_464740
def values : List Rect := band_join_values% Join464228_464484.values Join464484_464740.values
theorem valid : PacketGood 1403746633297165895468425674752 1208925819614629174706176 10240000000000000000000000000000000000000000000000000000000000000000000000 48 458200 464228 512 values :=
  merge_good Join464228_464484.valid Join464484_464740.valid
#print axioms valid
end Join464228_464740
