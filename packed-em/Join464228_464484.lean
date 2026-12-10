import Join464228_464356
import Join464356_464484
open Buthe.StageTwo.SharedBand
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Join464228_464484
def values : List Rect := band_join_values% Join464228_464356.values Join464356_464484.values
theorem valid : PacketGood 1403746633297165895468425674752 1208925819614629174706176 10240000000000000000000000000000000000000000000000000000000000000000000000 48 458200 464228 256 values :=
  merge_good Join464228_464356.valid Join464356_464484.valid
#print axioms valid
end Join464228_464484
