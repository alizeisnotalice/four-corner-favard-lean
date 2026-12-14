import Favard.FlatRunMesh2097152From8To16Upper
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh2097152From8To16Upper
open RunChecks
private theorem piece0 : CheckedRange (upperCellOK row v) 0 4096 :=
  upperSegment_checked row profile 0 4096 (by decide +kernel)
private theorem piece4096 : CheckedRange (upperCellOK row v) 4096 3 :=
  upperSegment_checked row profile 4096 3 (by decide +kernel)
private theorem piece4099 : CheckedRange (upperCellOK row v) 4099 1 :=
  upperSegment_checked row profile 4099 1 (by decide +kernel)
private theorem piece4100 : CheckedRange (upperCellOK row v) 4100 7 :=
  upperSegment_checked row profile 4100 7 (by decide +kernel)
private theorem piece4107 : CheckedRange (upperCellOK row v) 4107 1 :=
  upperSegment_checked row profile 4107 1 (by decide +kernel)
private theorem piece4108 : CheckedRange (upperCellOK row v) 4108 3 :=
  upperSegment_checked row profile 4108 3 (by decide +kernel)
private theorem piece4111 : CheckedRange (upperCellOK row v) 4111 1 :=
  upperSegment_checked row profile 4111 1 (by decide +kernel)
private theorem piece4112 : CheckedRange (upperCellOK row v) 4112 31 :=
  upperSegment_checked row profile 4112 31 (by decide +kernel)
private theorem piece4143 : CheckedRange (upperCellOK row v) 4143 1 :=
  upperSegment_checked row profile 4143 1 (by decide +kernel)
private theorem piece4144 : CheckedRange (upperCellOK row v) 4144 3 :=
  upperSegment_checked row profile 4144 3 (by decide +kernel)
private theorem piece4147 : CheckedRange (upperCellOK row v) 4147 1 :=
  upperSegment_checked row profile 4147 1 (by decide +kernel)
private theorem piece4148 : CheckedRange (upperCellOK row v) 4148 7 :=
  upperSegment_checked row profile 4148 7 (by decide +kernel)
private theorem piece4155 : CheckedRange (upperCellOK row v) 4155 1 :=
  upperSegment_checked row profile 4155 1 (by decide +kernel)
private theorem piece4156 : CheckedRange (upperCellOK row v) 4156 1 :=
  upperSegment_checked row profile 4156 1 (by decide +kernel)
private theorem piece4157 : CheckedRange (upperCellOK row v) 4157 2 :=
  upperSegment_checked row profile 4157 2 (by decide +kernel)
private theorem piece4159 : CheckedRange (upperCellOK row v) 4159 1 :=
  upperSegment_checked row profile 4159 1 (by decide +kernel)
private theorem piece4160 : CheckedRange (upperCellOK row v) 4160 127 :=
  upperSegment_checked row profile 4160 127 (by decide +kernel)
private theorem piece4287 : CheckedRange (upperCellOK row v) 4287 1 :=
  upperSegment_checked row profile 4287 1 (by decide +kernel)
private theorem piece4288 : CheckedRange (upperCellOK row v) 4288 3 :=
  upperSegment_checked row profile 4288 3 (by decide +kernel)
private theorem piece4291 : CheckedRange (upperCellOK row v) 4291 1 :=
  upperSegment_checked row profile 4291 1 (by decide +kernel)
private theorem piece4292 : CheckedRange (upperCellOK row v) 4292 7 :=
  upperSegment_checked row profile 4292 7 (by decide +kernel)
private theorem piece4299 : CheckedRange (upperCellOK row v) 4299 1 :=
  upperSegment_checked row profile 4299 1 (by decide +kernel)
private theorem piece4300 : CheckedRange (upperCellOK row v) 4300 1 :=
  upperSegment_checked row profile 4300 1 (by decide +kernel)
private theorem piece4301 : CheckedRange (upperCellOK row v) 4301 2 :=
  upperSegment_checked row profile 4301 2 (by decide +kernel)
private theorem piece4303 : CheckedRange (upperCellOK row v) 4303 1 :=
  upperSegment_checked row profile 4303 1 (by decide +kernel)
private theorem piece4304 : CheckedRange (upperCellOK row v) 4304 31 :=
  upperSegment_checked row profile 4304 31 (by decide +kernel)
private theorem piece4335 : CheckedRange (upperCellOK row v) 4335 1 :=
  upperSegment_checked row profile 4335 1 (by decide +kernel)
private theorem piece4336 : CheckedRange (upperCellOK row v) 4336 3 :=
  upperSegment_checked row profile 4336 3 (by decide +kernel)
private theorem piece4339 : CheckedRange (upperCellOK row v) 4339 1 :=
  upperSegment_checked row profile 4339 1 (by decide +kernel)
private theorem piece4340 : CheckedRange (upperCellOK row v) 4340 7 :=
  upperSegment_checked row profile 4340 7 (by decide +kernel)
private theorem piece4347 : CheckedRange (upperCellOK row v) 4347 1 :=
  upperSegment_checked row profile 4347 1 (by decide +kernel)
private theorem piece4348 : CheckedRange (upperCellOK row v) 4348 1 :=
  upperSegment_checked row profile 4348 1 (by decide +kernel)
private theorem piece4349 : CheckedRange (upperCellOK row v) 4349 2 :=
  upperSegment_checked row profile 4349 2 (by decide +kernel)
private theorem piece4351 : CheckedRange (upperCellOK row v) 4351 1 :=
  upperSegment_checked row profile 4351 1 (by decide +kernel)
private theorem piece4352 : CheckedRange (upperCellOK row v) 4352 511 :=
  upperSegment_checked row profile 4352 511 (by decide +kernel)
private theorem piece4863 : CheckedRange (upperCellOK row v) 4863 1 :=
  upperSegment_checked row profile 4863 1 (by decide +kernel)
private theorem piece4864 : CheckedRange (upperCellOK row v) 4864 3 :=
  upperSegment_checked row profile 4864 3 (by decide +kernel)
private theorem piece4867 : CheckedRange (upperCellOK row v) 4867 1 :=
  upperSegment_checked row profile 4867 1 (by decide +kernel)
private theorem piece4868 : CheckedRange (upperCellOK row v) 4868 7 :=
  upperSegment_checked row profile 4868 7 (by decide +kernel)
private theorem piece4875 : CheckedRange (upperCellOK row v) 4875 1 :=
  upperSegment_checked row profile 4875 1 (by decide +kernel)
private theorem piece4876 : CheckedRange (upperCellOK row v) 4876 1 :=
  upperSegment_checked row profile 4876 1 (by decide +kernel)
private theorem piece4877 : CheckedRange (upperCellOK row v) 4877 2 :=
  upperSegment_checked row profile 4877 2 (by decide +kernel)
private theorem piece4879 : CheckedRange (upperCellOK row v) 4879 1 :=
  upperSegment_checked row profile 4879 1 (by decide +kernel)
private theorem piece4880 : CheckedRange (upperCellOK row v) 4880 27 :=
  upperSegment_checked row profile 4880 27 (by decide +kernel)
private theorem piece4907 : CheckedRange (upperCellOK row v) 4907 5 :=
  upperSegment_checked row profile 4907 5 (by decide +kernel)
private theorem piece4912 : CheckedRange (upperCellOK row v) 4912 1 :=
  upperSegment_checked row profile 4912 1 (by decide +kernel)
private theorem piece4913 : CheckedRange (upperCellOK row v) 4913 2 :=
  upperSegment_checked row profile 4913 2 (by decide +kernel)
private theorem piece4915 : CheckedRange (upperCellOK row v) 4915 1 :=
  upperSegment_checked row profile 4915 1 (by decide +kernel)
private theorem piece4916 : CheckedRange (upperCellOK row v) 4916 3 :=
  upperSegment_checked row profile 4916 3 (by decide +kernel)
private theorem piece4919 : CheckedRange (upperCellOK row v) 4919 4 :=
  upperSegment_checked row profile 4919 4 (by decide +kernel)
private theorem piece4923 : CheckedRange (upperCellOK row v) 4923 1 :=
  upperSegment_checked row profile 4923 1 (by decide +kernel)
private theorem piece4924 : CheckedRange (upperCellOK row v) 4924 1 :=
  upperSegment_checked row profile 4924 1 (by decide +kernel)
private theorem piece4925 : CheckedRange (upperCellOK row v) 4925 2 :=
  upperSegment_checked row profile 4925 2 (by decide +kernel)
private theorem piece4927 : CheckedRange (upperCellOK row v) 4927 1 :=
  upperSegment_checked row profile 4927 1 (by decide +kernel)
private theorem piece4928 : CheckedRange (upperCellOK row v) 4928 120 :=
  upperSegment_checked row profile 4928 120 (by decide +kernel)
private theorem piece5048 : CheckedRange (upperCellOK row v) 5048 8 :=
  upperSegment_checked row profile 5048 8 (by decide +kernel)
private theorem piece5056 : CheckedRange (upperCellOK row v) 5056 1 :=
  upperSegment_checked row profile 5056 1 (by decide +kernel)
private theorem piece5057 : CheckedRange (upperCellOK row v) 5057 2 :=
  upperSegment_checked row profile 5057 2 (by decide +kernel)
private theorem piece5059 : CheckedRange (upperCellOK row v) 5059 1 :=
  upperSegment_checked row profile 5059 1 (by decide +kernel)
private theorem piece5060 : CheckedRange (upperCellOK row v) 5060 1 :=
  upperSegment_checked row profile 5060 1 (by decide +kernel)
private theorem piece5061 : CheckedRange (upperCellOK row v) 5061 6 :=
  upperSegment_checked row profile 5061 6 (by decide +kernel)
private theorem piece5067 : CheckedRange (upperCellOK row v) 5067 1 :=
  upperSegment_checked row profile 5067 1 (by decide +kernel)
private theorem piece5068 : CheckedRange (upperCellOK row v) 5068 1 :=
  upperSegment_checked row profile 5068 1 (by decide +kernel)
private theorem piece5069 : CheckedRange (upperCellOK row v) 5069 2 :=
  upperSegment_checked row profile 5069 2 (by decide +kernel)
private theorem piece5071 : CheckedRange (upperCellOK row v) 5071 1 :=
  upperSegment_checked row profile 5071 1 (by decide +kernel)
private theorem piece5072 : CheckedRange (upperCellOK row v) 5072 24 :=
  upperSegment_checked row profile 5072 24 (by decide +kernel)
private theorem piece5096 : CheckedRange (upperCellOK row v) 5096 8 :=
  upperSegment_checked row profile 5096 8 (by decide +kernel)
private theorem piece5104 : CheckedRange (upperCellOK row v) 5104 1 :=
  upperSegment_checked row profile 5104 1 (by decide +kernel)
private theorem piece5105 : CheckedRange (upperCellOK row v) 5105 2 :=
  upperSegment_checked row profile 5105 2 (by decide +kernel)
private theorem piece5107 : CheckedRange (upperCellOK row v) 5107 1 :=
  upperSegment_checked row profile 5107 1 (by decide +kernel)
private theorem piece5108 : CheckedRange (upperCellOK row v) 5108 3 :=
  upperSegment_checked row profile 5108 3 (by decide +kernel)
private theorem piece5111 : CheckedRange (upperCellOK row v) 5111 4 :=
  upperSegment_checked row profile 5111 4 (by decide +kernel)
private theorem piece5115 : CheckedRange (upperCellOK row v) 5115 1 :=
  upperSegment_checked row profile 5115 1 (by decide +kernel)
private theorem piece5116 : CheckedRange (upperCellOK row v) 5116 1 :=
  upperSegment_checked row profile 5116 1 (by decide +kernel)
private theorem piece5117 : CheckedRange (upperCellOK row v) 5117 2 :=
  upperSegment_checked row profile 5117 2 (by decide +kernel)
private theorem piece5119 : CheckedRange (upperCellOK row v) 5119 1 :=
  upperSegment_checked row profile 5119 1 (by decide +kernel)
private theorem piece5120 : CheckedRange (upperCellOK row v) 5120 2048 :=
  upperSegment_checked row profile 5120 2048 (by decide +kernel)
private theorem piece7168 : CheckedRange (upperCellOK row v) 7168 3 :=
  upperSegment_checked row profile 7168 3 (by decide +kernel)
private theorem piece7171 : CheckedRange (upperCellOK row v) 7171 1 :=
  upperSegment_checked row profile 7171 1 (by decide +kernel)
private theorem piece7172 : CheckedRange (upperCellOK row v) 7172 8 :=
  upperSegment_checked row profile 7172 8 (by decide +kernel)
private theorem piece7180 : CheckedRange (upperCellOK row v) 7180 4 :=
  upperSegment_checked row profile 7180 4 (by decide +kernel)
private theorem piece7184 : CheckedRange (upperCellOK row v) 7184 32 :=
  upperSegment_checked row profile 7184 32 (by decide +kernel)
private theorem piece7216 : CheckedRange (upperCellOK row v) 7216 3 :=
  upperSegment_checked row profile 7216 3 (by decide +kernel)
private theorem piece7219 : CheckedRange (upperCellOK row v) 7219 1 :=
  upperSegment_checked row profile 7219 1 (by decide +kernel)
private theorem piece7220 : CheckedRange (upperCellOK row v) 7220 8 :=
  upperSegment_checked row profile 7220 8 (by decide +kernel)
private theorem piece7228 : CheckedRange (upperCellOK row v) 7228 4 :=
  upperSegment_checked row profile 7228 4 (by decide +kernel)
private theorem piece7232 : CheckedRange (upperCellOK row v) 7232 128 :=
  upperSegment_checked row profile 7232 128 (by decide +kernel)
private theorem piece7360 : CheckedRange (upperCellOK row v) 7360 3 :=
  upperSegment_checked row profile 7360 3 (by decide +kernel)
private theorem piece7363 : CheckedRange (upperCellOK row v) 7363 1 :=
  upperSegment_checked row profile 7363 1 (by decide +kernel)
private theorem piece7364 : CheckedRange (upperCellOK row v) 7364 8 :=
  upperSegment_checked row profile 7364 8 (by decide +kernel)
private theorem piece7372 : CheckedRange (upperCellOK row v) 7372 4 :=
  upperSegment_checked row profile 7372 4 (by decide +kernel)
private theorem piece7376 : CheckedRange (upperCellOK row v) 7376 32 :=
  upperSegment_checked row profile 7376 32 (by decide +kernel)
private theorem piece7408 : CheckedRange (upperCellOK row v) 7408 4 :=
  upperSegment_checked row profile 7408 4 (by decide +kernel)
private theorem piece7412 : CheckedRange (upperCellOK row v) 7412 8 :=
  upperSegment_checked row profile 7412 8 (by decide +kernel)
private theorem piece7420 : CheckedRange (upperCellOK row v) 7420 4 :=
  upperSegment_checked row profile 7420 4 (by decide +kernel)
private theorem piece7424 : CheckedRange (upperCellOK row v) 7424 512 :=
  upperSegment_checked row profile 7424 512 (by decide +kernel)
private theorem piece7936 : CheckedRange (upperCellOK row v) 7936 3 :=
  upperSegment_checked row profile 7936 3 (by decide +kernel)
private theorem piece7939 : CheckedRange (upperCellOK row v) 7939 1 :=
  upperSegment_checked row profile 7939 1 (by decide +kernel)
private theorem piece7940 : CheckedRange (upperCellOK row v) 7940 8 :=
  upperSegment_checked row profile 7940 8 (by decide +kernel)
private theorem piece7948 : CheckedRange (upperCellOK row v) 7948 4 :=
  upperSegment_checked row profile 7948 4 (by decide +kernel)
private theorem piece7952 : CheckedRange (upperCellOK row v) 7952 32 :=
  upperSegment_checked row profile 7952 32 (by decide +kernel)
private theorem piece7984 : CheckedRange (upperCellOK row v) 7984 3 :=
  upperSegment_checked row profile 7984 3 (by decide +kernel)
private theorem piece7987 : CheckedRange (upperCellOK row v) 7987 1 :=
  upperSegment_checked row profile 7987 1 (by decide +kernel)
private theorem piece7988 : CheckedRange (upperCellOK row v) 7988 8 :=
  upperSegment_checked row profile 7988 8 (by decide +kernel)
private theorem piece7996 : CheckedRange (upperCellOK row v) 7996 123 :=
  upperSegment_checked row profile 7996 123 (by decide +kernel)
private theorem piece8119 : CheckedRange (upperCellOK row v) 8119 12 :=
  upperSegment_checked row profile 8119 12 (by decide +kernel)
private theorem piece8131 : CheckedRange (upperCellOK row v) 8131 1 :=
  upperSegment_checked row profile 8131 1 (by decide +kernel)
private theorem piece8132 : CheckedRange (upperCellOK row v) 8132 8 :=
  upperSegment_checked row profile 8132 8 (by decide +kernel)
private theorem piece8140 : CheckedRange (upperCellOK row v) 8140 27 :=
  upperSegment_checked row profile 8140 27 (by decide +kernel)
private theorem piece8167 : CheckedRange (upperCellOK row v) 8167 12 :=
  upperSegment_checked row profile 8167 12 (by decide +kernel)
private theorem piece8179 : CheckedRange (upperCellOK row v) 8179 9 :=
  upperSegment_checked row profile 8179 9 (by decide +kernel)
private theorem piece8188 : CheckedRange (upperCellOK row v) 8188 8187 :=
  upperSegment_checked row profile 8188 8187 (by decide +kernel)
private theorem piece16375 : CheckedRange (upperCellOK row v) 16375 8 :=
  upperSegment_checked row profile 16375 8 (by decide +kernel)
private theorem piece16383 : CheckedRange (upperCellOK row v) 16383 1 :=
  upperSegment_checked row profile 16383 1 (by decide +kernel)
private theorem piece16384 : CheckedRange (upperCellOK row v) 16384 1 :=
  upperSegment_checked row profile 16384 1 (by decide +kernel)
private theorem piece16385 : CheckedRange (upperCellOK row v) 16385 1 :=
  upperSegment_checked row profile 16385 1 (by decide +kernel)
private theorem piece16386 : CheckedRange (upperCellOK row v) 16386 1 :=
  upperSegment_checked row profile 16386 1 (by decide +kernel)
private theorem piece16387 : CheckedRange (upperCellOK row v) 16387 1 :=
  upperSegment_checked row profile 16387 1 (by decide +kernel)
private theorem piece16388 : CheckedRange (upperCellOK row v) 16388 1 :=
  upperSegment_checked row profile 16388 1 (by decide +kernel)
private theorem piece16389 : CheckedRange (upperCellOK row v) 16389 4 :=
  upperSegment_checked row profile 16389 4 (by decide +kernel)
private theorem piece16393 : CheckedRange (upperCellOK row v) 16393 2 :=
  upperSegment_checked row profile 16393 2 (by decide +kernel)
private theorem piece16395 : CheckedRange (upperCellOK row v) 16395 1 :=
  upperSegment_checked row profile 16395 1 (by decide +kernel)
private theorem piece16396 : CheckedRange (upperCellOK row v) 16396 1 :=
  upperSegment_checked row profile 16396 1 (by decide +kernel)
private theorem piece16397 : CheckedRange (upperCellOK row v) 16397 1 :=
  upperSegment_checked row profile 16397 1 (by decide +kernel)
private theorem piece16398 : CheckedRange (upperCellOK row v) 16398 1 :=
  upperSegment_checked row profile 16398 1 (by decide +kernel)
private theorem piece16399 : CheckedRange (upperCellOK row v) 16399 1 :=
  upperSegment_checked row profile 16399 1 (by decide +kernel)
private theorem piece16400 : CheckedRange (upperCellOK row v) 16400 1 :=
  upperSegment_checked row profile 16400 1 (by decide +kernel)
private theorem piece16401 : CheckedRange (upperCellOK row v) 16401 22 :=
  upperSegment_checked row profile 16401 22 (by decide +kernel)
private theorem whole0_4099 : CheckedRange (upperCellOK row v) 0 4099 :=
  checkedRange_join (start:=0) (n:=4096) (m:=3) piece0 piece4096
private theorem whole4099_8 : CheckedRange (upperCellOK row v) 4099 8 :=
  checkedRange_join (start:=4099) (n:=1) (m:=7) piece4099 piece4100
private theorem whole4107_4 : CheckedRange (upperCellOK row v) 4107 4 :=
  checkedRange_join (start:=4107) (n:=1) (m:=3) piece4107 piece4108
private theorem whole4111_32 : CheckedRange (upperCellOK row v) 4111 32 :=
  checkedRange_join (start:=4111) (n:=1) (m:=31) piece4111 piece4112
private theorem whole4143_4 : CheckedRange (upperCellOK row v) 4143 4 :=
  checkedRange_join (start:=4143) (n:=1) (m:=3) piece4143 piece4144
private theorem whole4147_8 : CheckedRange (upperCellOK row v) 4147 8 :=
  checkedRange_join (start:=4147) (n:=1) (m:=7) piece4147 piece4148
private theorem whole4155_2 : CheckedRange (upperCellOK row v) 4155 2 :=
  checkedRange_join (start:=4155) (n:=1) (m:=1) piece4155 piece4156
private theorem whole4157_3 : CheckedRange (upperCellOK row v) 4157 3 :=
  checkedRange_join (start:=4157) (n:=2) (m:=1) piece4157 piece4159
private theorem whole4160_128 : CheckedRange (upperCellOK row v) 4160 128 :=
  checkedRange_join (start:=4160) (n:=127) (m:=1) piece4160 piece4287
private theorem whole4288_4 : CheckedRange (upperCellOK row v) 4288 4 :=
  checkedRange_join (start:=4288) (n:=3) (m:=1) piece4288 piece4291
private theorem whole4292_8 : CheckedRange (upperCellOK row v) 4292 8 :=
  checkedRange_join (start:=4292) (n:=7) (m:=1) piece4292 piece4299
private theorem whole4300_3 : CheckedRange (upperCellOK row v) 4300 3 :=
  checkedRange_join (start:=4300) (n:=1) (m:=2) piece4300 piece4301
private theorem whole4303_32 : CheckedRange (upperCellOK row v) 4303 32 :=
  checkedRange_join (start:=4303) (n:=1) (m:=31) piece4303 piece4304
private theorem whole4335_4 : CheckedRange (upperCellOK row v) 4335 4 :=
  checkedRange_join (start:=4335) (n:=1) (m:=3) piece4335 piece4336
private theorem whole4339_8 : CheckedRange (upperCellOK row v) 4339 8 :=
  checkedRange_join (start:=4339) (n:=1) (m:=7) piece4339 piece4340
private theorem whole4347_2 : CheckedRange (upperCellOK row v) 4347 2 :=
  checkedRange_join (start:=4347) (n:=1) (m:=1) piece4347 piece4348
private theorem whole4349_3 : CheckedRange (upperCellOK row v) 4349 3 :=
  checkedRange_join (start:=4349) (n:=2) (m:=1) piece4349 piece4351
private theorem whole4352_512 : CheckedRange (upperCellOK row v) 4352 512 :=
  checkedRange_join (start:=4352) (n:=511) (m:=1) piece4352 piece4863
private theorem whole4864_4 : CheckedRange (upperCellOK row v) 4864 4 :=
  checkedRange_join (start:=4864) (n:=3) (m:=1) piece4864 piece4867
private theorem whole4868_8 : CheckedRange (upperCellOK row v) 4868 8 :=
  checkedRange_join (start:=4868) (n:=7) (m:=1) piece4868 piece4875
private theorem whole4876_3 : CheckedRange (upperCellOK row v) 4876 3 :=
  checkedRange_join (start:=4876) (n:=1) (m:=2) piece4876 piece4877
private theorem whole4879_28 : CheckedRange (upperCellOK row v) 4879 28 :=
  checkedRange_join (start:=4879) (n:=1) (m:=27) piece4879 piece4880
private theorem whole4907_6 : CheckedRange (upperCellOK row v) 4907 6 :=
  checkedRange_join (start:=4907) (n:=5) (m:=1) piece4907 piece4912
private theorem whole4913_3 : CheckedRange (upperCellOK row v) 4913 3 :=
  checkedRange_join (start:=4913) (n:=2) (m:=1) piece4913 piece4915
private theorem whole4916_7 : CheckedRange (upperCellOK row v) 4916 7 :=
  checkedRange_join (start:=4916) (n:=3) (m:=4) piece4916 piece4919
private theorem whole4923_2 : CheckedRange (upperCellOK row v) 4923 2 :=
  checkedRange_join (start:=4923) (n:=1) (m:=1) piece4923 piece4924
private theorem whole4925_3 : CheckedRange (upperCellOK row v) 4925 3 :=
  checkedRange_join (start:=4925) (n:=2) (m:=1) piece4925 piece4927
private theorem whole4928_128 : CheckedRange (upperCellOK row v) 4928 128 :=
  checkedRange_join (start:=4928) (n:=120) (m:=8) piece4928 piece5048
private theorem whole5056_3 : CheckedRange (upperCellOK row v) 5056 3 :=
  checkedRange_join (start:=5056) (n:=1) (m:=2) piece5056 piece5057
private theorem whole5059_2 : CheckedRange (upperCellOK row v) 5059 2 :=
  checkedRange_join (start:=5059) (n:=1) (m:=1) piece5059 piece5060
private theorem whole5061_7 : CheckedRange (upperCellOK row v) 5061 7 :=
  checkedRange_join (start:=5061) (n:=6) (m:=1) piece5061 piece5067
private theorem whole5068_3 : CheckedRange (upperCellOK row v) 5068 3 :=
  checkedRange_join (start:=5068) (n:=1) (m:=2) piece5068 piece5069
private theorem whole5071_25 : CheckedRange (upperCellOK row v) 5071 25 :=
  checkedRange_join (start:=5071) (n:=1) (m:=24) piece5071 piece5072
private theorem whole5096_9 : CheckedRange (upperCellOK row v) 5096 9 :=
  checkedRange_join (start:=5096) (n:=8) (m:=1) piece5096 piece5104
private theorem whole5105_3 : CheckedRange (upperCellOK row v) 5105 3 :=
  checkedRange_join (start:=5105) (n:=2) (m:=1) piece5105 piece5107
private theorem whole5108_7 : CheckedRange (upperCellOK row v) 5108 7 :=
  checkedRange_join (start:=5108) (n:=3) (m:=4) piece5108 piece5111
private theorem whole5115_2 : CheckedRange (upperCellOK row v) 5115 2 :=
  checkedRange_join (start:=5115) (n:=1) (m:=1) piece5115 piece5116
private theorem whole5117_3 : CheckedRange (upperCellOK row v) 5117 3 :=
  checkedRange_join (start:=5117) (n:=2) (m:=1) piece5117 piece5119
private theorem whole5120_2051 : CheckedRange (upperCellOK row v) 5120 2051 :=
  checkedRange_join (start:=5120) (n:=2048) (m:=3) piece5120 piece7168
private theorem whole7171_9 : CheckedRange (upperCellOK row v) 7171 9 :=
  checkedRange_join (start:=7171) (n:=1) (m:=8) piece7171 piece7172
private theorem whole7180_36 : CheckedRange (upperCellOK row v) 7180 36 :=
  checkedRange_join (start:=7180) (n:=4) (m:=32) piece7180 piece7184
private theorem whole7216_4 : CheckedRange (upperCellOK row v) 7216 4 :=
  checkedRange_join (start:=7216) (n:=3) (m:=1) piece7216 piece7219
private theorem whole7220_12 : CheckedRange (upperCellOK row v) 7220 12 :=
  checkedRange_join (start:=7220) (n:=8) (m:=4) piece7220 piece7228
private theorem whole7232_131 : CheckedRange (upperCellOK row v) 7232 131 :=
  checkedRange_join (start:=7232) (n:=128) (m:=3) piece7232 piece7360
private theorem whole7363_9 : CheckedRange (upperCellOK row v) 7363 9 :=
  checkedRange_join (start:=7363) (n:=1) (m:=8) piece7363 piece7364
private theorem whole7372_36 : CheckedRange (upperCellOK row v) 7372 36 :=
  checkedRange_join (start:=7372) (n:=4) (m:=32) piece7372 piece7376
private theorem whole7408_12 : CheckedRange (upperCellOK row v) 7408 12 :=
  checkedRange_join (start:=7408) (n:=4) (m:=8) piece7408 piece7412
private theorem whole7420_516 : CheckedRange (upperCellOK row v) 7420 516 :=
  checkedRange_join (start:=7420) (n:=4) (m:=512) piece7420 piece7424
private theorem whole7936_4 : CheckedRange (upperCellOK row v) 7936 4 :=
  checkedRange_join (start:=7936) (n:=3) (m:=1) piece7936 piece7939
private theorem whole7940_12 : CheckedRange (upperCellOK row v) 7940 12 :=
  checkedRange_join (start:=7940) (n:=8) (m:=4) piece7940 piece7948
private theorem whole7952_35 : CheckedRange (upperCellOK row v) 7952 35 :=
  checkedRange_join (start:=7952) (n:=32) (m:=3) piece7952 piece7984
private theorem whole7987_9 : CheckedRange (upperCellOK row v) 7987 9 :=
  checkedRange_join (start:=7987) (n:=1) (m:=8) piece7987 piece7988
private theorem whole7996_135 : CheckedRange (upperCellOK row v) 7996 135 :=
  checkedRange_join (start:=7996) (n:=123) (m:=12) piece7996 piece8119
private theorem whole8131_9 : CheckedRange (upperCellOK row v) 8131 9 :=
  checkedRange_join (start:=8131) (n:=1) (m:=8) piece8131 piece8132
private theorem whole8140_39 : CheckedRange (upperCellOK row v) 8140 39 :=
  checkedRange_join (start:=8140) (n:=27) (m:=12) piece8140 piece8167
private theorem whole8179_8196 : CheckedRange (upperCellOK row v) 8179 8196 :=
  checkedRange_join (start:=8179) (n:=9) (m:=8187) piece8179 piece8188
private theorem whole16375_9 : CheckedRange (upperCellOK row v) 16375 9 :=
  checkedRange_join (start:=16375) (n:=8) (m:=1) piece16375 piece16383
private theorem whole16384_2 : CheckedRange (upperCellOK row v) 16384 2 :=
  checkedRange_join (start:=16384) (n:=1) (m:=1) piece16384 piece16385
private theorem whole16386_2 : CheckedRange (upperCellOK row v) 16386 2 :=
  checkedRange_join (start:=16386) (n:=1) (m:=1) piece16386 piece16387
private theorem whole16388_5 : CheckedRange (upperCellOK row v) 16388 5 :=
  checkedRange_join (start:=16388) (n:=1) (m:=4) piece16388 piece16389
private theorem whole16393_3 : CheckedRange (upperCellOK row v) 16393 3 :=
  checkedRange_join (start:=16393) (n:=2) (m:=1) piece16393 piece16395
private theorem whole16396_2 : CheckedRange (upperCellOK row v) 16396 2 :=
  checkedRange_join (start:=16396) (n:=1) (m:=1) piece16396 piece16397
private theorem whole16398_2 : CheckedRange (upperCellOK row v) 16398 2 :=
  checkedRange_join (start:=16398) (n:=1) (m:=1) piece16398 piece16399
private theorem whole16400_23 : CheckedRange (upperCellOK row v) 16400 23 :=
  checkedRange_join (start:=16400) (n:=1) (m:=22) piece16400 piece16401
private theorem whole0_4107 : CheckedRange (upperCellOK row v) 0 4107 :=
  checkedRange_join (start:=0) (n:=4099) (m:=8) whole0_4099 whole4099_8
private theorem whole4107_36 : CheckedRange (upperCellOK row v) 4107 36 :=
  checkedRange_join (start:=4107) (n:=4) (m:=32) whole4107_4 whole4111_32
private theorem whole4143_12 : CheckedRange (upperCellOK row v) 4143 12 :=
  checkedRange_join (start:=4143) (n:=4) (m:=8) whole4143_4 whole4147_8
private theorem whole4155_5 : CheckedRange (upperCellOK row v) 4155 5 :=
  checkedRange_join (start:=4155) (n:=2) (m:=3) whole4155_2 whole4157_3
private theorem whole4160_132 : CheckedRange (upperCellOK row v) 4160 132 :=
  checkedRange_join (start:=4160) (n:=128) (m:=4) whole4160_128 whole4288_4
private theorem whole4292_11 : CheckedRange (upperCellOK row v) 4292 11 :=
  checkedRange_join (start:=4292) (n:=8) (m:=3) whole4292_8 whole4300_3
private theorem whole4303_36 : CheckedRange (upperCellOK row v) 4303 36 :=
  checkedRange_join (start:=4303) (n:=32) (m:=4) whole4303_32 whole4335_4
private theorem whole4339_10 : CheckedRange (upperCellOK row v) 4339 10 :=
  checkedRange_join (start:=4339) (n:=8) (m:=2) whole4339_8 whole4347_2
private theorem whole4349_515 : CheckedRange (upperCellOK row v) 4349 515 :=
  checkedRange_join (start:=4349) (n:=3) (m:=512) whole4349_3 whole4352_512
private theorem whole4864_12 : CheckedRange (upperCellOK row v) 4864 12 :=
  checkedRange_join (start:=4864) (n:=4) (m:=8) whole4864_4 whole4868_8
private theorem whole4876_31 : CheckedRange (upperCellOK row v) 4876 31 :=
  checkedRange_join (start:=4876) (n:=3) (m:=28) whole4876_3 whole4879_28
private theorem whole4907_9 : CheckedRange (upperCellOK row v) 4907 9 :=
  checkedRange_join (start:=4907) (n:=6) (m:=3) whole4907_6 whole4913_3
private theorem whole4916_9 : CheckedRange (upperCellOK row v) 4916 9 :=
  checkedRange_join (start:=4916) (n:=7) (m:=2) whole4916_7 whole4923_2
private theorem whole4925_131 : CheckedRange (upperCellOK row v) 4925 131 :=
  checkedRange_join (start:=4925) (n:=3) (m:=128) whole4925_3 whole4928_128
private theorem whole5056_5 : CheckedRange (upperCellOK row v) 5056 5 :=
  checkedRange_join (start:=5056) (n:=3) (m:=2) whole5056_3 whole5059_2
private theorem whole5061_10 : CheckedRange (upperCellOK row v) 5061 10 :=
  checkedRange_join (start:=5061) (n:=7) (m:=3) whole5061_7 whole5068_3
private theorem whole5071_34 : CheckedRange (upperCellOK row v) 5071 34 :=
  checkedRange_join (start:=5071) (n:=25) (m:=9) whole5071_25 whole5096_9
private theorem whole5105_10 : CheckedRange (upperCellOK row v) 5105 10 :=
  checkedRange_join (start:=5105) (n:=3) (m:=7) whole5105_3 whole5108_7
private theorem whole5115_5 : CheckedRange (upperCellOK row v) 5115 5 :=
  checkedRange_join (start:=5115) (n:=2) (m:=3) whole5115_2 whole5117_3
private theorem whole5120_2060 : CheckedRange (upperCellOK row v) 5120 2060 :=
  checkedRange_join (start:=5120) (n:=2051) (m:=9) whole5120_2051 whole7171_9
private theorem whole7180_40 : CheckedRange (upperCellOK row v) 7180 40 :=
  checkedRange_join (start:=7180) (n:=36) (m:=4) whole7180_36 whole7216_4
private theorem whole7220_143 : CheckedRange (upperCellOK row v) 7220 143 :=
  checkedRange_join (start:=7220) (n:=12) (m:=131) whole7220_12 whole7232_131
private theorem whole7363_45 : CheckedRange (upperCellOK row v) 7363 45 :=
  checkedRange_join (start:=7363) (n:=9) (m:=36) whole7363_9 whole7372_36
private theorem whole7408_528 : CheckedRange (upperCellOK row v) 7408 528 :=
  checkedRange_join (start:=7408) (n:=12) (m:=516) whole7408_12 whole7420_516
private theorem whole7936_16 : CheckedRange (upperCellOK row v) 7936 16 :=
  checkedRange_join (start:=7936) (n:=4) (m:=12) whole7936_4 whole7940_12
private theorem whole7952_44 : CheckedRange (upperCellOK row v) 7952 44 :=
  checkedRange_join (start:=7952) (n:=35) (m:=9) whole7952_35 whole7987_9
private theorem whole7996_144 : CheckedRange (upperCellOK row v) 7996 144 :=
  checkedRange_join (start:=7996) (n:=135) (m:=9) whole7996_135 whole8131_9
private theorem whole8140_8235 : CheckedRange (upperCellOK row v) 8140 8235 :=
  checkedRange_join (start:=8140) (n:=39) (m:=8196) whole8140_39 whole8179_8196
private theorem whole16375_11 : CheckedRange (upperCellOK row v) 16375 11 :=
  checkedRange_join (start:=16375) (n:=9) (m:=2) whole16375_9 whole16384_2
private theorem whole16386_7 : CheckedRange (upperCellOK row v) 16386 7 :=
  checkedRange_join (start:=16386) (n:=2) (m:=5) whole16386_2 whole16388_5
private theorem whole16393_5 : CheckedRange (upperCellOK row v) 16393 5 :=
  checkedRange_join (start:=16393) (n:=3) (m:=2) whole16393_3 whole16396_2
private theorem whole16398_25 : CheckedRange (upperCellOK row v) 16398 25 :=
  checkedRange_join (start:=16398) (n:=2) (m:=23) whole16398_2 whole16400_23
private theorem whole0_4143 : CheckedRange (upperCellOK row v) 0 4143 :=
  checkedRange_join (start:=0) (n:=4107) (m:=36) whole0_4107 whole4107_36
private theorem whole4143_17 : CheckedRange (upperCellOK row v) 4143 17 :=
  checkedRange_join (start:=4143) (n:=12) (m:=5) whole4143_12 whole4155_5
private theorem whole4160_143 : CheckedRange (upperCellOK row v) 4160 143 :=
  checkedRange_join (start:=4160) (n:=132) (m:=11) whole4160_132 whole4292_11
private theorem whole4303_46 : CheckedRange (upperCellOK row v) 4303 46 :=
  checkedRange_join (start:=4303) (n:=36) (m:=10) whole4303_36 whole4339_10
private theorem whole4349_527 : CheckedRange (upperCellOK row v) 4349 527 :=
  checkedRange_join (start:=4349) (n:=515) (m:=12) whole4349_515 whole4864_12
private theorem whole4876_40 : CheckedRange (upperCellOK row v) 4876 40 :=
  checkedRange_join (start:=4876) (n:=31) (m:=9) whole4876_31 whole4907_9
private theorem whole4916_140 : CheckedRange (upperCellOK row v) 4916 140 :=
  checkedRange_join (start:=4916) (n:=9) (m:=131) whole4916_9 whole4925_131
private theorem whole5056_15 : CheckedRange (upperCellOK row v) 5056 15 :=
  checkedRange_join (start:=5056) (n:=5) (m:=10) whole5056_5 whole5061_10
private theorem whole5071_44 : CheckedRange (upperCellOK row v) 5071 44 :=
  checkedRange_join (start:=5071) (n:=34) (m:=10) whole5071_34 whole5105_10
private theorem whole5115_2065 : CheckedRange (upperCellOK row v) 5115 2065 :=
  checkedRange_join (start:=5115) (n:=5) (m:=2060) whole5115_5 whole5120_2060
private theorem whole7180_183 : CheckedRange (upperCellOK row v) 7180 183 :=
  checkedRange_join (start:=7180) (n:=40) (m:=143) whole7180_40 whole7220_143
private theorem whole7363_573 : CheckedRange (upperCellOK row v) 7363 573 :=
  checkedRange_join (start:=7363) (n:=45) (m:=528) whole7363_45 whole7408_528
private theorem whole7936_60 : CheckedRange (upperCellOK row v) 7936 60 :=
  checkedRange_join (start:=7936) (n:=16) (m:=44) whole7936_16 whole7952_44
private theorem whole7996_8379 : CheckedRange (upperCellOK row v) 7996 8379 :=
  checkedRange_join (start:=7996) (n:=144) (m:=8235) whole7996_144 whole8140_8235
private theorem whole16375_18 : CheckedRange (upperCellOK row v) 16375 18 :=
  checkedRange_join (start:=16375) (n:=11) (m:=7) whole16375_11 whole16386_7
private theorem whole16393_30 : CheckedRange (upperCellOK row v) 16393 30 :=
  checkedRange_join (start:=16393) (n:=5) (m:=25) whole16393_5 whole16398_25
private theorem whole0_4160 : CheckedRange (upperCellOK row v) 0 4160 :=
  checkedRange_join (start:=0) (n:=4143) (m:=17) whole0_4143 whole4143_17
private theorem whole4160_189 : CheckedRange (upperCellOK row v) 4160 189 :=
  checkedRange_join (start:=4160) (n:=143) (m:=46) whole4160_143 whole4303_46
private theorem whole4349_567 : CheckedRange (upperCellOK row v) 4349 567 :=
  checkedRange_join (start:=4349) (n:=527) (m:=40) whole4349_527 whole4876_40
private theorem whole4916_155 : CheckedRange (upperCellOK row v) 4916 155 :=
  checkedRange_join (start:=4916) (n:=140) (m:=15) whole4916_140 whole5056_15
private theorem whole5071_2109 : CheckedRange (upperCellOK row v) 5071 2109 :=
  checkedRange_join (start:=5071) (n:=44) (m:=2065) whole5071_44 whole5115_2065
private theorem whole7180_756 : CheckedRange (upperCellOK row v) 7180 756 :=
  checkedRange_join (start:=7180) (n:=183) (m:=573) whole7180_183 whole7363_573
private theorem whole7936_8439 : CheckedRange (upperCellOK row v) 7936 8439 :=
  checkedRange_join (start:=7936) (n:=60) (m:=8379) whole7936_60 whole7996_8379
private theorem whole16375_48 : CheckedRange (upperCellOK row v) 16375 48 :=
  checkedRange_join (start:=16375) (n:=18) (m:=30) whole16375_18 whole16393_30
private theorem whole0_4349 : CheckedRange (upperCellOK row v) 0 4349 :=
  checkedRange_join (start:=0) (n:=4160) (m:=189) whole0_4160 whole4160_189
private theorem whole4349_722 : CheckedRange (upperCellOK row v) 4349 722 :=
  checkedRange_join (start:=4349) (n:=567) (m:=155) whole4349_567 whole4916_155
private theorem whole5071_2865 : CheckedRange (upperCellOK row v) 5071 2865 :=
  checkedRange_join (start:=5071) (n:=2109) (m:=756) whole5071_2109 whole7180_756
private theorem whole7936_8487 : CheckedRange (upperCellOK row v) 7936 8487 :=
  checkedRange_join (start:=7936) (n:=8439) (m:=48) whole7936_8439 whole16375_48
private theorem whole0_5071 : CheckedRange (upperCellOK row v) 0 5071 :=
  checkedRange_join (start:=0) (n:=4349) (m:=722) whole0_4349 whole4349_722
private theorem whole5071_11352 : CheckedRange (upperCellOK row v) 5071 11352 :=
  checkedRange_join (start:=5071) (n:=2865) (m:=8487) whole5071_2865 whole7936_8487
private theorem whole0_16423 : CheckedRange (upperCellOK row v) 0 16423 :=
  checkedRange_join (start:=0) (n:=5071) (m:=11352) whole0_5071 whole5071_11352
theorem checked0 : CheckedRange (upperCellOK row v) 0 16423 := whole0_16423
end Favard.BalancedRows.FlatRunMesh2097152From8To16Upper
