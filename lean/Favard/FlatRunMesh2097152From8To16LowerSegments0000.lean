import Favard.FlatRunMesh2097152From8To16Lower
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Favard.BalancedRows.FlatRunMesh2097152From8To16Lower
open RunChecks
private theorem piece0 : CheckedRange (lowerCellOK row v) 0 4096 :=
  lowerSegment_checked row profile 0 4096 (by decide +kernel)
private theorem piece4096 : CheckedRange (lowerCellOK row v) 4096 3 :=
  lowerSegment_checked row profile 4096 3 (by decide +kernel)
private theorem piece4099 : CheckedRange (lowerCellOK row v) 4099 1 :=
  lowerSegment_checked row profile 4099 1 (by decide +kernel)
private theorem piece4100 : CheckedRange (lowerCellOK row v) 4100 1 :=
  lowerSegment_checked row profile 4100 1 (by decide +kernel)
private theorem piece4101 : CheckedRange (lowerCellOK row v) 4101 7 :=
  lowerSegment_checked row profile 4101 7 (by decide +kernel)
private theorem piece4108 : CheckedRange (lowerCellOK row v) 4108 1 :=
  lowerSegment_checked row profile 4108 1 (by decide +kernel)
private theorem piece4109 : CheckedRange (lowerCellOK row v) 4109 3 :=
  lowerSegment_checked row profile 4109 3 (by decide +kernel)
private theorem piece4112 : CheckedRange (lowerCellOK row v) 4112 24 :=
  lowerSegment_checked row profile 4112 24 (by decide +kernel)
private theorem piece4136 : CheckedRange (lowerCellOK row v) 4136 8 :=
  lowerSegment_checked row profile 4136 8 (by decide +kernel)
private theorem piece4144 : CheckedRange (lowerCellOK row v) 4144 1 :=
  lowerSegment_checked row profile 4144 1 (by decide +kernel)
private theorem piece4145 : CheckedRange (lowerCellOK row v) 4145 3 :=
  lowerSegment_checked row profile 4145 3 (by decide +kernel)
private theorem piece4148 : CheckedRange (lowerCellOK row v) 4148 1 :=
  lowerSegment_checked row profile 4148 1 (by decide +kernel)
private theorem piece4149 : CheckedRange (lowerCellOK row v) 4149 7 :=
  lowerSegment_checked row profile 4149 7 (by decide +kernel)
private theorem piece4156 : CheckedRange (lowerCellOK row v) 4156 1 :=
  lowerSegment_checked row profile 4156 1 (by decide +kernel)
private theorem piece4157 : CheckedRange (lowerCellOK row v) 4157 3 :=
  lowerSegment_checked row profile 4157 3 (by decide +kernel)
private theorem piece4160 : CheckedRange (lowerCellOK row v) 4160 120 :=
  lowerSegment_checked row profile 4160 120 (by decide +kernel)
private theorem piece4280 : CheckedRange (lowerCellOK row v) 4280 8 :=
  lowerSegment_checked row profile 4280 8 (by decide +kernel)
private theorem piece4288 : CheckedRange (lowerCellOK row v) 4288 1 :=
  lowerSegment_checked row profile 4288 1 (by decide +kernel)
private theorem piece4289 : CheckedRange (lowerCellOK row v) 4289 2 :=
  lowerSegment_checked row profile 4289 2 (by decide +kernel)
private theorem piece4291 : CheckedRange (lowerCellOK row v) 4291 1 :=
  lowerSegment_checked row profile 4291 1 (by decide +kernel)
private theorem piece4292 : CheckedRange (lowerCellOK row v) 4292 1 :=
  lowerSegment_checked row profile 4292 1 (by decide +kernel)
private theorem piece4293 : CheckedRange (lowerCellOK row v) 4293 7 :=
  lowerSegment_checked row profile 4293 7 (by decide +kernel)
private theorem piece4300 : CheckedRange (lowerCellOK row v) 4300 1 :=
  lowerSegment_checked row profile 4300 1 (by decide +kernel)
private theorem piece4301 : CheckedRange (lowerCellOK row v) 4301 3 :=
  lowerSegment_checked row profile 4301 3 (by decide +kernel)
private theorem piece4304 : CheckedRange (lowerCellOK row v) 4304 24 :=
  lowerSegment_checked row profile 4304 24 (by decide +kernel)
private theorem piece4328 : CheckedRange (lowerCellOK row v) 4328 8 :=
  lowerSegment_checked row profile 4328 8 (by decide +kernel)
private theorem piece4336 : CheckedRange (lowerCellOK row v) 4336 1 :=
  lowerSegment_checked row profile 4336 1 (by decide +kernel)
private theorem piece4337 : CheckedRange (lowerCellOK row v) 4337 2 :=
  lowerSegment_checked row profile 4337 2 (by decide +kernel)
private theorem piece4339 : CheckedRange (lowerCellOK row v) 4339 1 :=
  lowerSegment_checked row profile 4339 1 (by decide +kernel)
private theorem piece4340 : CheckedRange (lowerCellOK row v) 4340 1 :=
  lowerSegment_checked row profile 4340 1 (by decide +kernel)
private theorem piece4341 : CheckedRange (lowerCellOK row v) 4341 7 :=
  lowerSegment_checked row profile 4341 7 (by decide +kernel)
private theorem piece4348 : CheckedRange (lowerCellOK row v) 4348 1 :=
  lowerSegment_checked row profile 4348 1 (by decide +kernel)
private theorem piece4349 : CheckedRange (lowerCellOK row v) 4349 3 :=
  lowerSegment_checked row profile 4349 3 (by decide +kernel)
private theorem piece4352 : CheckedRange (lowerCellOK row v) 4352 504 :=
  lowerSegment_checked row profile 4352 504 (by decide +kernel)
private theorem piece4856 : CheckedRange (lowerCellOK row v) 4856 8 :=
  lowerSegment_checked row profile 4856 8 (by decide +kernel)
private theorem piece4864 : CheckedRange (lowerCellOK row v) 4864 1 :=
  lowerSegment_checked row profile 4864 1 (by decide +kernel)
private theorem piece4865 : CheckedRange (lowerCellOK row v) 4865 2 :=
  lowerSegment_checked row profile 4865 2 (by decide +kernel)
private theorem piece4867 : CheckedRange (lowerCellOK row v) 4867 1 :=
  lowerSegment_checked row profile 4867 1 (by decide +kernel)
private theorem piece4868 : CheckedRange (lowerCellOK row v) 4868 1 :=
  lowerSegment_checked row profile 4868 1 (by decide +kernel)
private theorem piece4869 : CheckedRange (lowerCellOK row v) 4869 7 :=
  lowerSegment_checked row profile 4869 7 (by decide +kernel)
private theorem piece4876 : CheckedRange (lowerCellOK row v) 4876 1 :=
  lowerSegment_checked row profile 4876 1 (by decide +kernel)
private theorem piece4877 : CheckedRange (lowerCellOK row v) 4877 2 :=
  lowerSegment_checked row profile 4877 2 (by decide +kernel)
private theorem piece4879 : CheckedRange (lowerCellOK row v) 4879 1 :=
  lowerSegment_checked row profile 4879 1 (by decide +kernel)
private theorem piece4880 : CheckedRange (lowerCellOK row v) 4880 24 :=
  lowerSegment_checked row profile 4880 24 (by decide +kernel)
private theorem piece4904 : CheckedRange (lowerCellOK row v) 4904 8 :=
  lowerSegment_checked row profile 4904 8 (by decide +kernel)
private theorem piece4912 : CheckedRange (lowerCellOK row v) 4912 1 :=
  lowerSegment_checked row profile 4912 1 (by decide +kernel)
private theorem piece4913 : CheckedRange (lowerCellOK row v) 4913 2 :=
  lowerSegment_checked row profile 4913 2 (by decide +kernel)
private theorem piece4915 : CheckedRange (lowerCellOK row v) 4915 1 :=
  lowerSegment_checked row profile 4915 1 (by decide +kernel)
private theorem piece4916 : CheckedRange (lowerCellOK row v) 4916 1 :=
  lowerSegment_checked row profile 4916 1 (by decide +kernel)
private theorem piece4917 : CheckedRange (lowerCellOK row v) 4917 6 :=
  lowerSegment_checked row profile 4917 6 (by decide +kernel)
private theorem piece4923 : CheckedRange (lowerCellOK row v) 4923 1 :=
  lowerSegment_checked row profile 4923 1 (by decide +kernel)
private theorem piece4924 : CheckedRange (lowerCellOK row v) 4924 1 :=
  lowerSegment_checked row profile 4924 1 (by decide +kernel)
private theorem piece4925 : CheckedRange (lowerCellOK row v) 4925 2 :=
  lowerSegment_checked row profile 4925 2 (by decide +kernel)
private theorem piece4927 : CheckedRange (lowerCellOK row v) 4927 1 :=
  lowerSegment_checked row profile 4927 1 (by decide +kernel)
private theorem piece4928 : CheckedRange (lowerCellOK row v) 4928 119 :=
  lowerSegment_checked row profile 4928 119 (by decide +kernel)
private theorem piece5047 : CheckedRange (lowerCellOK row v) 5047 9 :=
  lowerSegment_checked row profile 5047 9 (by decide +kernel)
private theorem piece5056 : CheckedRange (lowerCellOK row v) 5056 1 :=
  lowerSegment_checked row profile 5056 1 (by decide +kernel)
private theorem piece5057 : CheckedRange (lowerCellOK row v) 5057 2 :=
  lowerSegment_checked row profile 5057 2 (by decide +kernel)
private theorem piece5059 : CheckedRange (lowerCellOK row v) 5059 1 :=
  lowerSegment_checked row profile 5059 1 (by decide +kernel)
private theorem piece5060 : CheckedRange (lowerCellOK row v) 5060 1 :=
  lowerSegment_checked row profile 5060 1 (by decide +kernel)
private theorem piece5061 : CheckedRange (lowerCellOK row v) 5061 6 :=
  lowerSegment_checked row profile 5061 6 (by decide +kernel)
private theorem piece5067 : CheckedRange (lowerCellOK row v) 5067 1 :=
  lowerSegment_checked row profile 5067 1 (by decide +kernel)
private theorem piece5068 : CheckedRange (lowerCellOK row v) 5068 1 :=
  lowerSegment_checked row profile 5068 1 (by decide +kernel)
private theorem piece5069 : CheckedRange (lowerCellOK row v) 5069 2 :=
  lowerSegment_checked row profile 5069 2 (by decide +kernel)
private theorem piece5071 : CheckedRange (lowerCellOK row v) 5071 1 :=
  lowerSegment_checked row profile 5071 1 (by decide +kernel)
private theorem piece5072 : CheckedRange (lowerCellOK row v) 5072 23 :=
  lowerSegment_checked row profile 5072 23 (by decide +kernel)
private theorem piece5095 : CheckedRange (lowerCellOK row v) 5095 9 :=
  lowerSegment_checked row profile 5095 9 (by decide +kernel)
private theorem piece5104 : CheckedRange (lowerCellOK row v) 5104 1 :=
  lowerSegment_checked row profile 5104 1 (by decide +kernel)
private theorem piece5105 : CheckedRange (lowerCellOK row v) 5105 2 :=
  lowerSegment_checked row profile 5105 2 (by decide +kernel)
private theorem piece5107 : CheckedRange (lowerCellOK row v) 5107 1 :=
  lowerSegment_checked row profile 5107 1 (by decide +kernel)
private theorem piece5108 : CheckedRange (lowerCellOK row v) 5108 1 :=
  lowerSegment_checked row profile 5108 1 (by decide +kernel)
private theorem piece5109 : CheckedRange (lowerCellOK row v) 5109 6 :=
  lowerSegment_checked row profile 5109 6 (by decide +kernel)
private theorem piece5115 : CheckedRange (lowerCellOK row v) 5115 1 :=
  lowerSegment_checked row profile 5115 1 (by decide +kernel)
private theorem piece5116 : CheckedRange (lowerCellOK row v) 5116 1 :=
  lowerSegment_checked row profile 5116 1 (by decide +kernel)
private theorem piece5117 : CheckedRange (lowerCellOK row v) 5117 2 :=
  lowerSegment_checked row profile 5117 2 (by decide +kernel)
private theorem piece5119 : CheckedRange (lowerCellOK row v) 5119 1 :=
  lowerSegment_checked row profile 5119 1 (by decide +kernel)
private theorem piece5120 : CheckedRange (lowerCellOK row v) 5120 2040 :=
  lowerSegment_checked row profile 5120 2040 (by decide +kernel)
private theorem piece7160 : CheckedRange (lowerCellOK row v) 7160 11 :=
  lowerSegment_checked row profile 7160 11 (by decide +kernel)
private theorem piece7171 : CheckedRange (lowerCellOK row v) 7171 1 :=
  lowerSegment_checked row profile 7171 1 (by decide +kernel)
private theorem piece7172 : CheckedRange (lowerCellOK row v) 7172 8 :=
  lowerSegment_checked row profile 7172 8 (by decide +kernel)
private theorem piece7180 : CheckedRange (lowerCellOK row v) 7180 1 :=
  lowerSegment_checked row profile 7180 1 (by decide +kernel)
private theorem piece7181 : CheckedRange (lowerCellOK row v) 7181 4 :=
  lowerSegment_checked row profile 7181 4 (by decide +kernel)
private theorem piece7185 : CheckedRange (lowerCellOK row v) 7185 31 :=
  lowerSegment_checked row profile 7185 31 (by decide +kernel)
private theorem piece7216 : CheckedRange (lowerCellOK row v) 7216 4 :=
  lowerSegment_checked row profile 7216 4 (by decide +kernel)
private theorem piece7220 : CheckedRange (lowerCellOK row v) 7220 8 :=
  lowerSegment_checked row profile 7220 8 (by decide +kernel)
private theorem piece7228 : CheckedRange (lowerCellOK row v) 7228 1 :=
  lowerSegment_checked row profile 7228 1 (by decide +kernel)
private theorem piece7229 : CheckedRange (lowerCellOK row v) 7229 3 :=
  lowerSegment_checked row profile 7229 3 (by decide +kernel)
private theorem piece7232 : CheckedRange (lowerCellOK row v) 7232 128 :=
  lowerSegment_checked row profile 7232 128 (by decide +kernel)
private theorem piece7360 : CheckedRange (lowerCellOK row v) 7360 4 :=
  lowerSegment_checked row profile 7360 4 (by decide +kernel)
private theorem piece7364 : CheckedRange (lowerCellOK row v) 7364 8 :=
  lowerSegment_checked row profile 7364 8 (by decide +kernel)
private theorem piece7372 : CheckedRange (lowerCellOK row v) 7372 1 :=
  lowerSegment_checked row profile 7372 1 (by decide +kernel)
private theorem piece7373 : CheckedRange (lowerCellOK row v) 7373 26 :=
  lowerSegment_checked row profile 7373 26 (by decide +kernel)
private theorem piece7399 : CheckedRange (lowerCellOK row v) 7399 12 :=
  lowerSegment_checked row profile 7399 12 (by decide +kernel)
private theorem piece7411 : CheckedRange (lowerCellOK row v) 7411 1 :=
  lowerSegment_checked row profile 7411 1 (by decide +kernel)
private theorem piece7412 : CheckedRange (lowerCellOK row v) 7412 8 :=
  lowerSegment_checked row profile 7412 8 (by decide +kernel)
private theorem piece7420 : CheckedRange (lowerCellOK row v) 7420 4 :=
  lowerSegment_checked row profile 7420 4 (by decide +kernel)
private theorem piece7424 : CheckedRange (lowerCellOK row v) 7424 512 :=
  lowerSegment_checked row profile 7424 512 (by decide +kernel)
private theorem piece7936 : CheckedRange (lowerCellOK row v) 7936 4 :=
  lowerSegment_checked row profile 7936 4 (by decide +kernel)
private theorem piece7940 : CheckedRange (lowerCellOK row v) 7940 8 :=
  lowerSegment_checked row profile 7940 8 (by decide +kernel)
private theorem piece7948 : CheckedRange (lowerCellOK row v) 7948 1 :=
  lowerSegment_checked row profile 7948 1 (by decide +kernel)
private theorem piece7949 : CheckedRange (lowerCellOK row v) 7949 4 :=
  lowerSegment_checked row profile 7949 4 (by decide +kernel)
private theorem piece7953 : CheckedRange (lowerCellOK row v) 7953 31 :=
  lowerSegment_checked row profile 7953 31 (by decide +kernel)
private theorem piece7984 : CheckedRange (lowerCellOK row v) 7984 4 :=
  lowerSegment_checked row profile 7984 4 (by decide +kernel)
private theorem piece7988 : CheckedRange (lowerCellOK row v) 7988 8 :=
  lowerSegment_checked row profile 7988 8 (by decide +kernel)
private theorem piece7996 : CheckedRange (lowerCellOK row v) 7996 3 :=
  lowerSegment_checked row profile 7996 3 (by decide +kernel)
private theorem piece7999 : CheckedRange (lowerCellOK row v) 7999 121 :=
  lowerSegment_checked row profile 7999 121 (by decide +kernel)
private theorem piece8120 : CheckedRange (lowerCellOK row v) 8120 12 :=
  lowerSegment_checked row profile 8120 12 (by decide +kernel)
private theorem piece8132 : CheckedRange (lowerCellOK row v) 8132 9 :=
  lowerSegment_checked row profile 8132 9 (by decide +kernel)
private theorem piece8141 : CheckedRange (lowerCellOK row v) 8141 27 :=
  lowerSegment_checked row profile 8141 27 (by decide +kernel)
private theorem piece8168 : CheckedRange (lowerCellOK row v) 8168 12 :=
  lowerSegment_checked row profile 8168 12 (by decide +kernel)
private theorem piece8180 : CheckedRange (lowerCellOK row v) 8180 9 :=
  lowerSegment_checked row profile 8180 9 (by decide +kernel)
private theorem piece8189 : CheckedRange (lowerCellOK row v) 8189 8186 :=
  lowerSegment_checked row profile 8189 8186 (by decide +kernel)
private theorem piece16375 : CheckedRange (lowerCellOK row v) 16375 8 :=
  lowerSegment_checked row profile 16375 8 (by decide +kernel)
private theorem piece16383 : CheckedRange (lowerCellOK row v) 16383 1 :=
  lowerSegment_checked row profile 16383 1 (by decide +kernel)
private theorem piece16384 : CheckedRange (lowerCellOK row v) 16384 1 :=
  lowerSegment_checked row profile 16384 1 (by decide +kernel)
private theorem piece16385 : CheckedRange (lowerCellOK row v) 16385 1 :=
  lowerSegment_checked row profile 16385 1 (by decide +kernel)
private theorem piece16386 : CheckedRange (lowerCellOK row v) 16386 1 :=
  lowerSegment_checked row profile 16386 1 (by decide +kernel)
private theorem piece16387 : CheckedRange (lowerCellOK row v) 16387 1 :=
  lowerSegment_checked row profile 16387 1 (by decide +kernel)
private theorem piece16388 : CheckedRange (lowerCellOK row v) 16388 1 :=
  lowerSegment_checked row profile 16388 1 (by decide +kernel)
private theorem piece16389 : CheckedRange (lowerCellOK row v) 16389 2 :=
  lowerSegment_checked row profile 16389 2 (by decide +kernel)
private theorem piece16391 : CheckedRange (lowerCellOK row v) 16391 4 :=
  lowerSegment_checked row profile 16391 4 (by decide +kernel)
private theorem piece16395 : CheckedRange (lowerCellOK row v) 16395 1 :=
  lowerSegment_checked row profile 16395 1 (by decide +kernel)
private theorem piece16396 : CheckedRange (lowerCellOK row v) 16396 1 :=
  lowerSegment_checked row profile 16396 1 (by decide +kernel)
private theorem piece16397 : CheckedRange (lowerCellOK row v) 16397 1 :=
  lowerSegment_checked row profile 16397 1 (by decide +kernel)
private theorem piece16398 : CheckedRange (lowerCellOK row v) 16398 1 :=
  lowerSegment_checked row profile 16398 1 (by decide +kernel)
private theorem piece16399 : CheckedRange (lowerCellOK row v) 16399 1 :=
  lowerSegment_checked row profile 16399 1 (by decide +kernel)
private theorem piece16400 : CheckedRange (lowerCellOK row v) 16400 1 :=
  lowerSegment_checked row profile 16400 1 (by decide +kernel)
private theorem piece16401 : CheckedRange (lowerCellOK row v) 16401 23 :=
  lowerSegment_checked row profile 16401 23 (by decide +kernel)
private theorem whole0_4099 : CheckedRange (lowerCellOK row v) 0 4099 :=
  checkedRange_join (start:=0) (n:=4096) (m:=3) piece0 piece4096
private theorem whole4099_2 : CheckedRange (lowerCellOK row v) 4099 2 :=
  checkedRange_join (start:=4099) (n:=1) (m:=1) piece4099 piece4100
private theorem whole4101_8 : CheckedRange (lowerCellOK row v) 4101 8 :=
  checkedRange_join (start:=4101) (n:=7) (m:=1) piece4101 piece4108
private theorem whole4109_27 : CheckedRange (lowerCellOK row v) 4109 27 :=
  checkedRange_join (start:=4109) (n:=3) (m:=24) piece4109 piece4112
private theorem whole4136_9 : CheckedRange (lowerCellOK row v) 4136 9 :=
  checkedRange_join (start:=4136) (n:=8) (m:=1) piece4136 piece4144
private theorem whole4145_4 : CheckedRange (lowerCellOK row v) 4145 4 :=
  checkedRange_join (start:=4145) (n:=3) (m:=1) piece4145 piece4148
private theorem whole4149_8 : CheckedRange (lowerCellOK row v) 4149 8 :=
  checkedRange_join (start:=4149) (n:=7) (m:=1) piece4149 piece4156
private theorem whole4157_123 : CheckedRange (lowerCellOK row v) 4157 123 :=
  checkedRange_join (start:=4157) (n:=3) (m:=120) piece4157 piece4160
private theorem whole4280_9 : CheckedRange (lowerCellOK row v) 4280 9 :=
  checkedRange_join (start:=4280) (n:=8) (m:=1) piece4280 piece4288
private theorem whole4289_3 : CheckedRange (lowerCellOK row v) 4289 3 :=
  checkedRange_join (start:=4289) (n:=2) (m:=1) piece4289 piece4291
private theorem whole4292_8 : CheckedRange (lowerCellOK row v) 4292 8 :=
  checkedRange_join (start:=4292) (n:=1) (m:=7) piece4292 piece4293
private theorem whole4300_4 : CheckedRange (lowerCellOK row v) 4300 4 :=
  checkedRange_join (start:=4300) (n:=1) (m:=3) piece4300 piece4301
private theorem whole4304_32 : CheckedRange (lowerCellOK row v) 4304 32 :=
  checkedRange_join (start:=4304) (n:=24) (m:=8) piece4304 piece4328
private theorem whole4336_3 : CheckedRange (lowerCellOK row v) 4336 3 :=
  checkedRange_join (start:=4336) (n:=1) (m:=2) piece4336 piece4337
private theorem whole4339_2 : CheckedRange (lowerCellOK row v) 4339 2 :=
  checkedRange_join (start:=4339) (n:=1) (m:=1) piece4339 piece4340
private theorem whole4341_8 : CheckedRange (lowerCellOK row v) 4341 8 :=
  checkedRange_join (start:=4341) (n:=7) (m:=1) piece4341 piece4348
private theorem whole4349_507 : CheckedRange (lowerCellOK row v) 4349 507 :=
  checkedRange_join (start:=4349) (n:=3) (m:=504) piece4349 piece4352
private theorem whole4856_9 : CheckedRange (lowerCellOK row v) 4856 9 :=
  checkedRange_join (start:=4856) (n:=8) (m:=1) piece4856 piece4864
private theorem whole4865_3 : CheckedRange (lowerCellOK row v) 4865 3 :=
  checkedRange_join (start:=4865) (n:=2) (m:=1) piece4865 piece4867
private theorem whole4868_8 : CheckedRange (lowerCellOK row v) 4868 8 :=
  checkedRange_join (start:=4868) (n:=1) (m:=7) piece4868 piece4869
private theorem whole4876_3 : CheckedRange (lowerCellOK row v) 4876 3 :=
  checkedRange_join (start:=4876) (n:=1) (m:=2) piece4876 piece4877
private theorem whole4879_25 : CheckedRange (lowerCellOK row v) 4879 25 :=
  checkedRange_join (start:=4879) (n:=1) (m:=24) piece4879 piece4880
private theorem whole4904_9 : CheckedRange (lowerCellOK row v) 4904 9 :=
  checkedRange_join (start:=4904) (n:=8) (m:=1) piece4904 piece4912
private theorem whole4913_3 : CheckedRange (lowerCellOK row v) 4913 3 :=
  checkedRange_join (start:=4913) (n:=2) (m:=1) piece4913 piece4915
private theorem whole4916_7 : CheckedRange (lowerCellOK row v) 4916 7 :=
  checkedRange_join (start:=4916) (n:=1) (m:=6) piece4916 piece4917
private theorem whole4923_2 : CheckedRange (lowerCellOK row v) 4923 2 :=
  checkedRange_join (start:=4923) (n:=1) (m:=1) piece4923 piece4924
private theorem whole4925_3 : CheckedRange (lowerCellOK row v) 4925 3 :=
  checkedRange_join (start:=4925) (n:=2) (m:=1) piece4925 piece4927
private theorem whole4928_128 : CheckedRange (lowerCellOK row v) 4928 128 :=
  checkedRange_join (start:=4928) (n:=119) (m:=9) piece4928 piece5047
private theorem whole5056_3 : CheckedRange (lowerCellOK row v) 5056 3 :=
  checkedRange_join (start:=5056) (n:=1) (m:=2) piece5056 piece5057
private theorem whole5059_2 : CheckedRange (lowerCellOK row v) 5059 2 :=
  checkedRange_join (start:=5059) (n:=1) (m:=1) piece5059 piece5060
private theorem whole5061_7 : CheckedRange (lowerCellOK row v) 5061 7 :=
  checkedRange_join (start:=5061) (n:=6) (m:=1) piece5061 piece5067
private theorem whole5068_3 : CheckedRange (lowerCellOK row v) 5068 3 :=
  checkedRange_join (start:=5068) (n:=1) (m:=2) piece5068 piece5069
private theorem whole5071_24 : CheckedRange (lowerCellOK row v) 5071 24 :=
  checkedRange_join (start:=5071) (n:=1) (m:=23) piece5071 piece5072
private theorem whole5095_10 : CheckedRange (lowerCellOK row v) 5095 10 :=
  checkedRange_join (start:=5095) (n:=9) (m:=1) piece5095 piece5104
private theorem whole5105_3 : CheckedRange (lowerCellOK row v) 5105 3 :=
  checkedRange_join (start:=5105) (n:=2) (m:=1) piece5105 piece5107
private theorem whole5108_7 : CheckedRange (lowerCellOK row v) 5108 7 :=
  checkedRange_join (start:=5108) (n:=1) (m:=6) piece5108 piece5109
private theorem whole5115_2 : CheckedRange (lowerCellOK row v) 5115 2 :=
  checkedRange_join (start:=5115) (n:=1) (m:=1) piece5115 piece5116
private theorem whole5117_3 : CheckedRange (lowerCellOK row v) 5117 3 :=
  checkedRange_join (start:=5117) (n:=2) (m:=1) piece5117 piece5119
private theorem whole5120_2051 : CheckedRange (lowerCellOK row v) 5120 2051 :=
  checkedRange_join (start:=5120) (n:=2040) (m:=11) piece5120 piece7160
private theorem whole7171_9 : CheckedRange (lowerCellOK row v) 7171 9 :=
  checkedRange_join (start:=7171) (n:=1) (m:=8) piece7171 piece7172
private theorem whole7180_5 : CheckedRange (lowerCellOK row v) 7180 5 :=
  checkedRange_join (start:=7180) (n:=1) (m:=4) piece7180 piece7181
private theorem whole7185_35 : CheckedRange (lowerCellOK row v) 7185 35 :=
  checkedRange_join (start:=7185) (n:=31) (m:=4) piece7185 piece7216
private theorem whole7220_9 : CheckedRange (lowerCellOK row v) 7220 9 :=
  checkedRange_join (start:=7220) (n:=8) (m:=1) piece7220 piece7228
private theorem whole7229_131 : CheckedRange (lowerCellOK row v) 7229 131 :=
  checkedRange_join (start:=7229) (n:=3) (m:=128) piece7229 piece7232
private theorem whole7360_12 : CheckedRange (lowerCellOK row v) 7360 12 :=
  checkedRange_join (start:=7360) (n:=4) (m:=8) piece7360 piece7364
private theorem whole7372_27 : CheckedRange (lowerCellOK row v) 7372 27 :=
  checkedRange_join (start:=7372) (n:=1) (m:=26) piece7372 piece7373
private theorem whole7399_13 : CheckedRange (lowerCellOK row v) 7399 13 :=
  checkedRange_join (start:=7399) (n:=12) (m:=1) piece7399 piece7411
private theorem whole7412_12 : CheckedRange (lowerCellOK row v) 7412 12 :=
  checkedRange_join (start:=7412) (n:=8) (m:=4) piece7412 piece7420
private theorem whole7424_516 : CheckedRange (lowerCellOK row v) 7424 516 :=
  checkedRange_join (start:=7424) (n:=512) (m:=4) piece7424 piece7936
private theorem whole7940_9 : CheckedRange (lowerCellOK row v) 7940 9 :=
  checkedRange_join (start:=7940) (n:=8) (m:=1) piece7940 piece7948
private theorem whole7949_35 : CheckedRange (lowerCellOK row v) 7949 35 :=
  checkedRange_join (start:=7949) (n:=4) (m:=31) piece7949 piece7953
private theorem whole7984_12 : CheckedRange (lowerCellOK row v) 7984 12 :=
  checkedRange_join (start:=7984) (n:=4) (m:=8) piece7984 piece7988
private theorem whole7996_124 : CheckedRange (lowerCellOK row v) 7996 124 :=
  checkedRange_join (start:=7996) (n:=3) (m:=121) piece7996 piece7999
private theorem whole8120_21 : CheckedRange (lowerCellOK row v) 8120 21 :=
  checkedRange_join (start:=8120) (n:=12) (m:=9) piece8120 piece8132
private theorem whole8141_39 : CheckedRange (lowerCellOK row v) 8141 39 :=
  checkedRange_join (start:=8141) (n:=27) (m:=12) piece8141 piece8168
private theorem whole8180_8195 : CheckedRange (lowerCellOK row v) 8180 8195 :=
  checkedRange_join (start:=8180) (n:=9) (m:=8186) piece8180 piece8189
private theorem whole16375_9 : CheckedRange (lowerCellOK row v) 16375 9 :=
  checkedRange_join (start:=16375) (n:=8) (m:=1) piece16375 piece16383
private theorem whole16384_2 : CheckedRange (lowerCellOK row v) 16384 2 :=
  checkedRange_join (start:=16384) (n:=1) (m:=1) piece16384 piece16385
private theorem whole16386_2 : CheckedRange (lowerCellOK row v) 16386 2 :=
  checkedRange_join (start:=16386) (n:=1) (m:=1) piece16386 piece16387
private theorem whole16388_3 : CheckedRange (lowerCellOK row v) 16388 3 :=
  checkedRange_join (start:=16388) (n:=1) (m:=2) piece16388 piece16389
private theorem whole16391_5 : CheckedRange (lowerCellOK row v) 16391 5 :=
  checkedRange_join (start:=16391) (n:=4) (m:=1) piece16391 piece16395
private theorem whole16396_2 : CheckedRange (lowerCellOK row v) 16396 2 :=
  checkedRange_join (start:=16396) (n:=1) (m:=1) piece16396 piece16397
private theorem whole16398_2 : CheckedRange (lowerCellOK row v) 16398 2 :=
  checkedRange_join (start:=16398) (n:=1) (m:=1) piece16398 piece16399
private theorem whole16400_24 : CheckedRange (lowerCellOK row v) 16400 24 :=
  checkedRange_join (start:=16400) (n:=1) (m:=23) piece16400 piece16401
private theorem whole0_4101 : CheckedRange (lowerCellOK row v) 0 4101 :=
  checkedRange_join (start:=0) (n:=4099) (m:=2) whole0_4099 whole4099_2
private theorem whole4101_35 : CheckedRange (lowerCellOK row v) 4101 35 :=
  checkedRange_join (start:=4101) (n:=8) (m:=27) whole4101_8 whole4109_27
private theorem whole4136_13 : CheckedRange (lowerCellOK row v) 4136 13 :=
  checkedRange_join (start:=4136) (n:=9) (m:=4) whole4136_9 whole4145_4
private theorem whole4149_131 : CheckedRange (lowerCellOK row v) 4149 131 :=
  checkedRange_join (start:=4149) (n:=8) (m:=123) whole4149_8 whole4157_123
private theorem whole4280_12 : CheckedRange (lowerCellOK row v) 4280 12 :=
  checkedRange_join (start:=4280) (n:=9) (m:=3) whole4280_9 whole4289_3
private theorem whole4292_12 : CheckedRange (lowerCellOK row v) 4292 12 :=
  checkedRange_join (start:=4292) (n:=8) (m:=4) whole4292_8 whole4300_4
private theorem whole4304_35 : CheckedRange (lowerCellOK row v) 4304 35 :=
  checkedRange_join (start:=4304) (n:=32) (m:=3) whole4304_32 whole4336_3
private theorem whole4339_10 : CheckedRange (lowerCellOK row v) 4339 10 :=
  checkedRange_join (start:=4339) (n:=2) (m:=8) whole4339_2 whole4341_8
private theorem whole4349_516 : CheckedRange (lowerCellOK row v) 4349 516 :=
  checkedRange_join (start:=4349) (n:=507) (m:=9) whole4349_507 whole4856_9
private theorem whole4865_11 : CheckedRange (lowerCellOK row v) 4865 11 :=
  checkedRange_join (start:=4865) (n:=3) (m:=8) whole4865_3 whole4868_8
private theorem whole4876_28 : CheckedRange (lowerCellOK row v) 4876 28 :=
  checkedRange_join (start:=4876) (n:=3) (m:=25) whole4876_3 whole4879_25
private theorem whole4904_12 : CheckedRange (lowerCellOK row v) 4904 12 :=
  checkedRange_join (start:=4904) (n:=9) (m:=3) whole4904_9 whole4913_3
private theorem whole4916_9 : CheckedRange (lowerCellOK row v) 4916 9 :=
  checkedRange_join (start:=4916) (n:=7) (m:=2) whole4916_7 whole4923_2
private theorem whole4925_131 : CheckedRange (lowerCellOK row v) 4925 131 :=
  checkedRange_join (start:=4925) (n:=3) (m:=128) whole4925_3 whole4928_128
private theorem whole5056_5 : CheckedRange (lowerCellOK row v) 5056 5 :=
  checkedRange_join (start:=5056) (n:=3) (m:=2) whole5056_3 whole5059_2
private theorem whole5061_10 : CheckedRange (lowerCellOK row v) 5061 10 :=
  checkedRange_join (start:=5061) (n:=7) (m:=3) whole5061_7 whole5068_3
private theorem whole5071_34 : CheckedRange (lowerCellOK row v) 5071 34 :=
  checkedRange_join (start:=5071) (n:=24) (m:=10) whole5071_24 whole5095_10
private theorem whole5105_10 : CheckedRange (lowerCellOK row v) 5105 10 :=
  checkedRange_join (start:=5105) (n:=3) (m:=7) whole5105_3 whole5108_7
private theorem whole5115_5 : CheckedRange (lowerCellOK row v) 5115 5 :=
  checkedRange_join (start:=5115) (n:=2) (m:=3) whole5115_2 whole5117_3
private theorem whole5120_2060 : CheckedRange (lowerCellOK row v) 5120 2060 :=
  checkedRange_join (start:=5120) (n:=2051) (m:=9) whole5120_2051 whole7171_9
private theorem whole7180_40 : CheckedRange (lowerCellOK row v) 7180 40 :=
  checkedRange_join (start:=7180) (n:=5) (m:=35) whole7180_5 whole7185_35
private theorem whole7220_140 : CheckedRange (lowerCellOK row v) 7220 140 :=
  checkedRange_join (start:=7220) (n:=9) (m:=131) whole7220_9 whole7229_131
private theorem whole7360_39 : CheckedRange (lowerCellOK row v) 7360 39 :=
  checkedRange_join (start:=7360) (n:=12) (m:=27) whole7360_12 whole7372_27
private theorem whole7399_25 : CheckedRange (lowerCellOK row v) 7399 25 :=
  checkedRange_join (start:=7399) (n:=13) (m:=12) whole7399_13 whole7412_12
private theorem whole7424_525 : CheckedRange (lowerCellOK row v) 7424 525 :=
  checkedRange_join (start:=7424) (n:=516) (m:=9) whole7424_516 whole7940_9
private theorem whole7949_47 : CheckedRange (lowerCellOK row v) 7949 47 :=
  checkedRange_join (start:=7949) (n:=35) (m:=12) whole7949_35 whole7984_12
private theorem whole7996_145 : CheckedRange (lowerCellOK row v) 7996 145 :=
  checkedRange_join (start:=7996) (n:=124) (m:=21) whole7996_124 whole8120_21
private theorem whole8141_8234 : CheckedRange (lowerCellOK row v) 8141 8234 :=
  checkedRange_join (start:=8141) (n:=39) (m:=8195) whole8141_39 whole8180_8195
private theorem whole16375_11 : CheckedRange (lowerCellOK row v) 16375 11 :=
  checkedRange_join (start:=16375) (n:=9) (m:=2) whole16375_9 whole16384_2
private theorem whole16386_5 : CheckedRange (lowerCellOK row v) 16386 5 :=
  checkedRange_join (start:=16386) (n:=2) (m:=3) whole16386_2 whole16388_3
private theorem whole16391_7 : CheckedRange (lowerCellOK row v) 16391 7 :=
  checkedRange_join (start:=16391) (n:=5) (m:=2) whole16391_5 whole16396_2
private theorem whole16398_26 : CheckedRange (lowerCellOK row v) 16398 26 :=
  checkedRange_join (start:=16398) (n:=2) (m:=24) whole16398_2 whole16400_24
private theorem whole0_4136 : CheckedRange (lowerCellOK row v) 0 4136 :=
  checkedRange_join (start:=0) (n:=4101) (m:=35) whole0_4101 whole4101_35
private theorem whole4136_144 : CheckedRange (lowerCellOK row v) 4136 144 :=
  checkedRange_join (start:=4136) (n:=13) (m:=131) whole4136_13 whole4149_131
private theorem whole4280_24 : CheckedRange (lowerCellOK row v) 4280 24 :=
  checkedRange_join (start:=4280) (n:=12) (m:=12) whole4280_12 whole4292_12
private theorem whole4304_45 : CheckedRange (lowerCellOK row v) 4304 45 :=
  checkedRange_join (start:=4304) (n:=35) (m:=10) whole4304_35 whole4339_10
private theorem whole4349_527 : CheckedRange (lowerCellOK row v) 4349 527 :=
  checkedRange_join (start:=4349) (n:=516) (m:=11) whole4349_516 whole4865_11
private theorem whole4876_40 : CheckedRange (lowerCellOK row v) 4876 40 :=
  checkedRange_join (start:=4876) (n:=28) (m:=12) whole4876_28 whole4904_12
private theorem whole4916_140 : CheckedRange (lowerCellOK row v) 4916 140 :=
  checkedRange_join (start:=4916) (n:=9) (m:=131) whole4916_9 whole4925_131
private theorem whole5056_15 : CheckedRange (lowerCellOK row v) 5056 15 :=
  checkedRange_join (start:=5056) (n:=5) (m:=10) whole5056_5 whole5061_10
private theorem whole5071_44 : CheckedRange (lowerCellOK row v) 5071 44 :=
  checkedRange_join (start:=5071) (n:=34) (m:=10) whole5071_34 whole5105_10
private theorem whole5115_2065 : CheckedRange (lowerCellOK row v) 5115 2065 :=
  checkedRange_join (start:=5115) (n:=5) (m:=2060) whole5115_5 whole5120_2060
private theorem whole7180_180 : CheckedRange (lowerCellOK row v) 7180 180 :=
  checkedRange_join (start:=7180) (n:=40) (m:=140) whole7180_40 whole7220_140
private theorem whole7360_64 : CheckedRange (lowerCellOK row v) 7360 64 :=
  checkedRange_join (start:=7360) (n:=39) (m:=25) whole7360_39 whole7399_25
private theorem whole7424_572 : CheckedRange (lowerCellOK row v) 7424 572 :=
  checkedRange_join (start:=7424) (n:=525) (m:=47) whole7424_525 whole7949_47
private theorem whole7996_8379 : CheckedRange (lowerCellOK row v) 7996 8379 :=
  checkedRange_join (start:=7996) (n:=145) (m:=8234) whole7996_145 whole8141_8234
private theorem whole16375_16 : CheckedRange (lowerCellOK row v) 16375 16 :=
  checkedRange_join (start:=16375) (n:=11) (m:=5) whole16375_11 whole16386_5
private theorem whole16391_33 : CheckedRange (lowerCellOK row v) 16391 33 :=
  checkedRange_join (start:=16391) (n:=7) (m:=26) whole16391_7 whole16398_26
private theorem whole0_4280 : CheckedRange (lowerCellOK row v) 0 4280 :=
  checkedRange_join (start:=0) (n:=4136) (m:=144) whole0_4136 whole4136_144
private theorem whole4280_69 : CheckedRange (lowerCellOK row v) 4280 69 :=
  checkedRange_join (start:=4280) (n:=24) (m:=45) whole4280_24 whole4304_45
private theorem whole4349_567 : CheckedRange (lowerCellOK row v) 4349 567 :=
  checkedRange_join (start:=4349) (n:=527) (m:=40) whole4349_527 whole4876_40
private theorem whole4916_155 : CheckedRange (lowerCellOK row v) 4916 155 :=
  checkedRange_join (start:=4916) (n:=140) (m:=15) whole4916_140 whole5056_15
private theorem whole5071_2109 : CheckedRange (lowerCellOK row v) 5071 2109 :=
  checkedRange_join (start:=5071) (n:=44) (m:=2065) whole5071_44 whole5115_2065
private theorem whole7180_244 : CheckedRange (lowerCellOK row v) 7180 244 :=
  checkedRange_join (start:=7180) (n:=180) (m:=64) whole7180_180 whole7360_64
private theorem whole7424_8951 : CheckedRange (lowerCellOK row v) 7424 8951 :=
  checkedRange_join (start:=7424) (n:=572) (m:=8379) whole7424_572 whole7996_8379
private theorem whole16375_49 : CheckedRange (lowerCellOK row v) 16375 49 :=
  checkedRange_join (start:=16375) (n:=16) (m:=33) whole16375_16 whole16391_33
private theorem whole0_4349 : CheckedRange (lowerCellOK row v) 0 4349 :=
  checkedRange_join (start:=0) (n:=4280) (m:=69) whole0_4280 whole4280_69
private theorem whole4349_722 : CheckedRange (lowerCellOK row v) 4349 722 :=
  checkedRange_join (start:=4349) (n:=567) (m:=155) whole4349_567 whole4916_155
private theorem whole5071_2353 : CheckedRange (lowerCellOK row v) 5071 2353 :=
  checkedRange_join (start:=5071) (n:=2109) (m:=244) whole5071_2109 whole7180_244
private theorem whole7424_9000 : CheckedRange (lowerCellOK row v) 7424 9000 :=
  checkedRange_join (start:=7424) (n:=8951) (m:=49) whole7424_8951 whole16375_49
private theorem whole0_5071 : CheckedRange (lowerCellOK row v) 0 5071 :=
  checkedRange_join (start:=0) (n:=4349) (m:=722) whole0_4349 whole4349_722
private theorem whole5071_11353 : CheckedRange (lowerCellOK row v) 5071 11353 :=
  checkedRange_join (start:=5071) (n:=2353) (m:=9000) whole5071_2353 whole7424_9000
private theorem whole0_16424 : CheckedRange (lowerCellOK row v) 0 16424 :=
  checkedRange_join (start:=0) (n:=5071) (m:=11353) whole0_5071 whole5071_11353
theorem checked0 : CheckedRange (lowerCellOK row v) 0 16424 := whole0_16424
end Favard.BalancedRows.FlatRunMesh2097152From8To16Lower
