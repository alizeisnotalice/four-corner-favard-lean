import Favard.CoarseTangent122816.Data
namespace Favard.CoarseTangent122816
open DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem pos0 : checkRange (posTest row) 0 128 = true := by decide +kernel
theorem pos1 : checkRange (posTest row) 128 128 = true := by decide +kernel
theorem pos2 : checkRange (posTest row) 256 128 = true := by decide +kernel
theorem pos3 : checkRange (posTest row) 384 128 = true := by decide +kernel
theorem pos4 : checkRange (posTest row) 512 128 = true := by decide +kernel
theorem pos5 : checkRange (posTest row) 640 128 = true := by decide +kernel
theorem pos6 : checkRange (posTest row) 768 128 = true := by decide +kernel
theorem pos7 : checkRange (posTest row) 896 128 = true := by decide +kernel
theorem pos8 : checkRange (posTest row) 1024 128 = true := by decide +kernel
theorem pos9 : checkRange (posTest row) 1152 128 = true := by decide +kernel
theorem pos10 : checkRange (posTest row) 1280 128 = true := by decide +kernel
theorem pos11 : checkRange (posTest row) 1408 128 = true := by decide +kernel
theorem pos12 : checkRange (posTest row) 1536 128 = true := by decide +kernel
theorem pos13 : checkRange (posTest row) 1664 128 = true := by decide +kernel
theorem pos14 : checkRange (posTest row) 1792 128 = true := by decide +kernel
theorem pos15 : checkRange (posTest row) 1920 128 = true := by decide +kernel
theorem pos16 : checkRange (posTest row) 2048 128 = true := by decide +kernel
theorem pos17 : checkRange (posTest row) 2176 128 = true := by decide +kernel
theorem pos18 : checkRange (posTest row) 2304 128 = true := by decide +kernel
theorem pos19 : checkRange (posTest row) 2432 128 = true := by decide +kernel
theorem pos20 : checkRange (posTest row) 2560 128 = true := by decide +kernel
theorem pos21 : checkRange (posTest row) 2688 128 = true := by decide +kernel
theorem pos22 : checkRange (posTest row) 2816 128 = true := by decide +kernel
theorem pos23 : checkRange (posTest row) 2944 128 = true := by decide +kernel
theorem pos24 : checkRange (posTest row) 3072 128 = true := by decide +kernel
theorem pos25 : checkRange (posTest row) 3200 128 = true := by decide +kernel
theorem pos26 : checkRange (posTest row) 3328 128 = true := by decide +kernel
theorem pos27 : checkRange (posTest row) 3456 128 = true := by decide +kernel
theorem pos28 : checkRange (posTest row) 3584 128 = true := by decide +kernel
theorem pos29 : checkRange (posTest row) 3712 128 = true := by decide +kernel
theorem pos30 : checkRange (posTest row) 3840 128 = true := by decide +kernel
theorem pos31 : checkRange (posTest row) 3968 128 = true := by decide +kernel
end Favard.CoarseTangent122816
