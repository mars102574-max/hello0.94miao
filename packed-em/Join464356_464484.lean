import Split002
import Split003
open Buthe.StageTwo.SharedBand
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Join464356_464484
def values : List Rect := band_join_values% Split002.values Split003.values
theorem valid : PacketGood 1403746633297165895468425674752 1208925819614629174706176 10240000000000000000000000000000000000000000000000000000000000000000000000 48 458200 464356 128 values :=
  merge_good Split002.valid Split003.valid
#print axioms valid
end Join464356_464484
