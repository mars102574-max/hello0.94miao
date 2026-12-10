import Split000
import Split001
open Buthe.StageTwo.SharedBand
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Join464228_464356
def values : List Rect := band_join_values% Split000.values Split001.values
theorem valid : PacketGood 1403746633297165895468425674752 1208925819614629174706176 10240000000000000000000000000000000000000000000000000000000000000000000000 48 458200 464228 128 values :=
  merge_good Split000.valid Split001.valid
#print axioms valid
end Join464228_464356
