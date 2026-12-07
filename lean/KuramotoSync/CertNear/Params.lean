import KuramotoSync.NearChecker

namespace KuramotoSync.CertNear.Params

open KuramotoSync.NearChecker

def np699 : NearParams where
  mu := (699 / 1000 : Rat)
  Delta := (1 / 2500000 : Rat)
  h := (6 / 125 : Rat)
  k := (7 / 5 : Rat)
  dSplit := (3 / 100 : Rat)
  Sstar := (100001 / 1000000000000 : Rat)
  beta := (54421 / 5000000000 : Rat)
  Phi := (62693 / 2500000000000 : Rat)
  alpha := (15835869 / 100000000000 : Rat)
  Ostar := (6018153 / 1000000000000 : Rat)
  h2Cap := (8773 / 12500 : Rat)
  m0 := (1583187 / 50000000 : Rat)
  m3 := (99456771 / 500000000 : Rat)
  M := (18814391 / 62500000 : Rat)
  epsOpp := (5321292535333 / 312500000000000000 : Rat)
  eps4Cut := (1632413352611 / 78125000000000000 : Rat)
  etaTorq := (239361 / 1000000000 : Rat)
  q := (349374877 / 500000000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_near_scalars : checkNearScalars np699 = true := by decide +kernel

def cp0 : CaseParams where
  a := (19319 / 19601 : Rat)
  b := (19879 / 19601 : Rat)
  dLo := (0 : Rat)
  dHi := (3 / 100 : Rat)
  gB := (7 / 250 : Rat)
  tau := (1 / 4000 : Rat)
  gam := (11 / 5000000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (69 / 250 : Rat)
  Modd := (271 / 1000 : Rat)
  SadjC := (21 / 40 : Rat)
  Rw := (51109 / 1000 : Rat)
  Cmin := (17 : Rat)
  rTop0 := (96743 / 250000 : Rat)
  rTop1 := (15479 / 40000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case0_scalars : checkCaseScalars np699 cp0 = true := by decide +kernel

def fpMain0 : MainFP where
  m3L := 198913542000
  MU := 301030256000
  betaU := 10884200
  muL := 699000000000
  epsU := 17028137
  eps4U := 20894891
  dLoL := 0
  dHiU := 30000000000
  MevenL := 276000000000
  ModdL := 271000000000
  SadjL := 525000000000
  AeU := 13411127313506
  AoU := 13635275953184
  LL := 3886169614880
  k16U := 31360000000000
  tauU := 250000000

set_option maxHeartbeats 4000000 in
theorem eq_fpMain0 : mkMainFP np699 cp0 = fpMain0 := by decide +kernel

def fpStray0_0 : StrayFP where
  sameAB := false
  afU := 985612978930
  bfU := 1014182949850
  af2L := 971432944234
  af2U := 971432944235
  bf2L := 1028567055765
  bf2U := 1028567055766
  diff2U := 57134111531
  baU := 1028987007610
  k0fU := 1380421550380
  k1fU := 1420435840365
  MfU := 276000000000
  MotU := 271239361000
  SfHiU := 515000000000
  SoHiU := 500000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 351250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 17000000000000
  gamU := 2200000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray0_0 : mkStrayFP np699 cp0 (orientParams np699 cp0 false) = fpStray0_0 := by decide +kernel

def fpStray0_1 : StrayFP where
  sameAB := false
  afU := 1014182949850
  bfU := 985612978930
  af2L := 1028567055765
  af2U := 1028567055766
  bf2L := 971432944234
  bf2U := 971432944235
  diff2U := 57134111531
  baU := 971829568892
  k0fU := 1420435840365
  k1fU := 1380421550380
  MfU := 271000000000
  MotU := 276239361000
  SfHiU := 500000000000
  SoHiU := 515000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 351250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 17000000000000
  gamU := 2200000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray0_1 : mkStrayFP np699 cp0 (orientParams np699 cp0 true) = fpStray0_1 := by decide +kernel

def cp1 : CaseParams where
  a := (2399 / 2501 : Rat)
  b := (2599 / 2501 : Rat)
  dLo := (3 / 100 : Rat)
  dHi := (3 / 50 : Rat)
  gB := (3 / 100 : Rat)
  tau := (1 / 4000 : Rat)
  gam := (1 / 500000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (71 / 250 : Rat)
  Modd := (133 / 500 : Rat)
  SadjC := (21 / 40 : Rat)
  Rw := (301579 / 5000 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (389281 / 1000000 : Rat)
  rTop1 := (97323 / 250000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case1_scalars : checkCaseScalars np699 cp1 = true := by decide +kernel

def fpMain1 : MainFP where
  m3L := 198913542000
  MU := 301030256000
  betaU := 10884200
  muL := 699000000000
  epsU := 17028137
  eps4U := 20894891
  dLoL := 30000000000
  dHiU := 60000000000
  MevenL := 284000000000
  ModdL := 266000000000
  SadjL := 525000000000
  AeU := 13229952077049
  AoU := 13860425295312
  LL := 3884169614880
  k16U := 31360000000000
  tauU := 250000000

set_option maxHeartbeats 4000000 in
theorem eq_fpMain1 : mkMainFP np699 cp1 = fpMain1 := by decide +kernel

def fpStray1_0 : StrayFP where
  sameAB := false
  afU := 959216313475
  bfU := 1039184326270
  af2L := 920095936035
  af2U := 920095936036
  bf2L := 1079904063964
  bf2U := 1079904063965
  diff2U := 159808127929
  baU := 1083368070030
  k0fU := 1347210465564
  k1fU := 1459524802001
  MfU := 284000000000
  MotU := 266239361000
  SfHiU := 530000000000
  SoHiU := 485000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 351250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 2000000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray1_0 : mkStrayFP np699 cp1 (orientParams np699 cp1 false) = fpStray1_0 := by decide +kernel

def fpStray1_1 : StrayFP where
  sameAB := false
  afU := 1039184326270
  bfU := 959216313475
  af2L := 1079904063964
  af2U := 1079904063965
  bf2L := 920095936035
  bf2U := 920095936036
  diff2U := 159808127929
  baU := 923047325895
  k0fU := 1459524802001
  k1fU := 1347210465564
  MfU := 266000000000
  MotU := 284239361000
  SfHiU := 485000000000
  SoHiU := 530000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 351250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 2000000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray1_1 : mkStrayFP np699 cp1 (orientParams np699 cp1 true) = fpStray1_1 := by decide +kernel

def cp2 : CaseParams where
  a := (623 / 677 : Rat)
  b := (727 / 677 : Rat)
  dLo := (3 / 50 : Rat)
  dHi := (9 / 100 : Rat)
  gB := (21 / 500 : Rat)
  tau := (1 / 4000 : Rat)
  gam := (1 / 625000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (29 / 100 : Rat)
  Modd := (32 / 125 : Rat)
  SadjC := (261 / 500 : Rat)
  Rw := (322783 / 5000 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (386987 / 1000000 : Rat)
  rTop1 := (6047 / 15625 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case2_scalars : checkCaseScalars np699 cp2 = true := by decide +kernel

def fpMain2 : MainFP where
  m3L := 198913542000
  MU := 301030256000
  betaU := 10884200
  muL := 699000000000
  epsU := 17028137
  eps4U := 20894891
  dLoL := 60000000000
  dHiU := 90000000000
  MevenL := 290000000000
  ModdL := 256000000000
  SadjL := 522000000000
  AeU := 12999339828089
  AoU := 14229001388714
  LL := 3872169614880
  k16U := 31360000000000
  tauU := 250000000

set_option maxHeartbeats 4000000 in
theorem eq_fpMain2 : mkMainFP np699 cp2 = fpMain2 := by decide +kernel

def fpStray2_0 : StrayFP where
  sameAB := false
  afU := 920236336780
  bfU := 1073855243723
  af2L := 846834915530
  af2U := 846834915531
  bf2L := 1153165084469
  bf2U := 1153165084470
  diff2U := 306330168940
  baU := 1166934189407
  k0fU := 1303713892710
  k1fU := 1521348314607
  MfU := 290000000000
  MotU := 256239361000
  SfHiU := 545000000000
  SoHiU := 470000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 345250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1600000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray2_0 : mkStrayFP np699 cp2 (orientParams np699 cp2 false) = fpStray2_0 := by decide +kernel

def fpStray2_1 : StrayFP where
  sameAB := false
  afU := 1073855243723
  bfU := 920236336780
  af2L := 1153165084469
  af2U := 1153165084470
  bf2L := 846834915530
  bf2U := 846834915531
  diff2U := 306330168940
  baU := 856946354884
  k0fU := 1521348314607
  k1fU := 1303713892710
  MfU := 256000000000
  MotU := 290239361000
  SfHiU := 470000000000
  SoHiU := 545000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 345250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1600000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray2_1 : mkStrayFP np699 cp2 (orientParams np699 cp2 true) = fpStray2_1 := by decide +kernel

def cp3 : CaseParams where
  a := (161 / 181 : Rat)
  b := (199 / 181 : Rat)
  dLo := (9 / 100 : Rat)
  dHi := (1 / 8 : Rat)
  gB := (27 / 500 : Rat)
  tau := (1 / 4000 : Rat)
  gam := (9 / 5000000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (37 / 125 : Rat)
  Modd := (123 / 500 : Rat)
  SadjC := (519 / 1000 : Rat)
  Rw := (820753 / 10000 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (385033 / 1000000 : Rat)
  rTop1 := (48133 / 125000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case3_scalars : checkCaseScalars np699 cp3 = true := by decide +kernel

def fpMain3 : MainFP where
  m3L := 198913542000
  MU := 301030256000
  betaU := 10884200
  muL := 699000000000
  epsU := 17028137
  eps4U := 20894891
  dLoL := 90000000000
  dHiU := 125000000000
  MevenL := 296000000000
  ModdL := 246000000000
  SadjL := 519000000000
  AeU := 12842926188733
  AoU := 14554404536863
  LL := 3860169614880
  k16U := 31360000000000
  tauU := 250000000

set_option maxHeartbeats 4000000 in
theorem eq_fpMain3 : mkMainFP np699 cp3 = fpMain3 := by decide +kernel

def fpStray3_0 : StrayFP where
  sameAB := false
  afU := 889502762431
  bfU := 1099447513813
  af2L := 791215164372
  af2U := 791215164373
  bf2L := 1208784835627
  bf2U := 1208784835628
  diff2U := 417569671256
  baU := 1236024844721
  k0fU := 1273366834171
  k1fU := 1573913043479
  MfU := 296000000000
  MotU := 246239361000
  SfHiU := 562500000000
  SoHiU := 455000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 339250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1800000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray3_0 : mkStrayFP np699 cp3 (orientParams np699 cp3 false) = fpStray3_0 := by decide +kernel

def fpStray3_1 : StrayFP where
  sameAB := false
  afU := 1099447513813
  bfU := 889502762431
  af2L := 1208784835627
  af2U := 1208784835628
  bf2L := 791215164372
  bf2U := 791215164373
  diff2U := 417569671256
  baU := 809045226131
  k0fU := 1573913043479
  k1fU := 1273366834171
  MfU := 246000000000
  MotU := 296239361000
  SfHiU := 455000000000
  SoHiU := 562500000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 339250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1800000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray3_1 : mkStrayFP np699 cp3 (orientParams np699 cp3 true) = fpStray3_1 := by decide +kernel

def cp4 : CaseParams where
  a := (97 / 113 : Rat)
  b := (127 / 113 : Rat)
  dLo := (1 / 8 : Rat)
  dHi := (4 / 25 : Rat)
  gB := (33 / 500 : Rat)
  tau := (1 / 4000 : Rat)
  gam := (7 / 5000000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (18814391 / 62500000 : Rat)
  Modd := (59 / 250 : Rat)
  SadjC := (129 / 250 : Rat)
  Rw := (611947 / 5000 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (19133 / 50000 : Rat)
  rTop1 := (23907 / 62500 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case4_scalars : checkCaseScalars np699 cp4 = true := by decide +kernel

def fpMain4 : MainFP where
  m3L := 198913542000
  MU := 301030256000
  betaU := 10884200
  muL := 699000000000
  epsU := 17028137
  eps4U := 20894891
  dLoL := 125000000000
  dHiU := 160000000000
  MevenL := 301030256000
  ModdL := 236000000000
  SadjL := 516000000000
  AeU := 12703383966768
  AoU := 14919851206292
  LL := 3848169614880
  k16U := 31360000000000
  tauU := 250000000

set_option maxHeartbeats 4000000 in
theorem eq_fpMain4 : mkMainFP np699 cp4 = fpMain4 := by decide +kernel

def fpStray4_0 : StrayFP where
  sameAB := false
  afU := 858407079647
  bfU := 1123893805310
  af2L := 736862714386
  af2U := 736862714387
  bf2L := 1263137285613
  bf2U := 1263137285614
  diff2U := 526274571228
  baU := 1309278350516
  k0fU := 1245669291339
  k1fU := 1630927835052
  MfU := 301030256000
  MotU := 236239361000
  SfHiU := 580000000000
  SoHiU := 437500000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 333250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1400000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray4_0 : mkStrayFP np699 cp4 (orientParams np699 cp4 false) = fpStray4_0 := by decide +kernel

def fpStray4_1 : StrayFP where
  sameAB := false
  afU := 1123893805310
  bfU := 858407079647
  af2L := 1263137285613
  af2U := 1263137285614
  bf2L := 736862714386
  bf2U := 736862714387
  diff2U := 526274571228
  baU := 763779527560
  k0fU := 1630927835052
  k1fU := 1245669291339
  MfU := 236000000000
  MotU := 301030256000
  SfHiU := 437500000000
  SoHiU := 580000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 333250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1400000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray4_1 : mkStrayFP np699 cp4 (orientParams np699 cp4 true) = fpStray4_1 := by decide +kernel

def cp5 : CaseParams where
  a := (223 / 257 : Rat)
  b := (287 / 257 : Rat)
  dLo := (4 / 25 : Rat)
  dHi := (1 : Rat)
  gB := (33 / 500 : Rat)
  tau := (1 / 4000 : Rat)
  gam := (7 / 5000000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (18814391 / 62500000 : Rat)
  Modd := (113 / 500 : Rat)
  SadjC := (64 / 125 : Rat)
  Rw := (1752037 / 10000 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (376569 / 1000000 : Rat)
  rTop1 := (15057 / 40000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case5_scalars : checkCaseScalars np699 cp5 = true := by decide +kernel

def fpMain5 : MainFP where
  m3L := 198913542000
  MU := 301030256000
  betaU := 10884200
  muL := 699000000000
  epsU := 17028137
  eps4U := 20894891
  dLoL := 160000000000
  dHiU := 1000000000000
  MevenL := 301030256000
  ModdL := 226000000000
  SadjL := 512000000000
  AeU := 12743319452707
  AoU := 14806460616542
  LL := 3848169614880
  k16U := 31360000000000
  tauU := 250000000

set_option maxHeartbeats 4000000 in
theorem eq_fpMain5 : mkMainFP np699 cp5 = fpMain5 := by decide +kernel

def fpStray5_0 : StrayFP where
  sameAB := false
  afU := 867704280156
  bfU := 1116731517510
  af2L := 752910717800
  af2U := 752910717801
  bf2L := 1247089282199
  bf2U := 1247089282200
  diff2U := 494178564400
  baU := 1286995515696
  k0fU := 1253658536586
  k1fU := 1613452914799
  MfU := 301030256000
  MotU := 226239361000
  SfHiU := 602060512000
  SoHiU := 420000000000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 325250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1400000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray5_0 : mkStrayFP np699 cp5 (orientParams np699 cp5 false) = fpStray5_0 := by decide +kernel

def fpStray5_1 : StrayFP where
  sameAB := false
  afU := 1116731517510
  bfU := 867704280156
  af2L := 1247089282199
  af2U := 1247089282200
  bf2L := 752910717800
  bf2U := 752910717801
  diff2U := 494178564400
  baU := 777003484321
  k0fU := 1613452914799
  k1fU := 1253658536586
  MfU := 226000000000
  MotU := 301030256000
  SfHiU := 420000000000
  SoHiU := 602060512000
  etaU := 239361000
  qL := 698749754000
  qU := 698749754000
  alphaU := 158358690
  SadjMaxU := 325250246000
  m3L := 198913542000
  muL := 699000000000
  epsU := 17028137
  CminU := 16000000000000
  gamU := 1400000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray5_1 : mkStrayFP np699 cp5 (orientParams np699 cp5 true) = fpStray5_1 := by decide +kernel

end KuramotoSync.CertNear.Params
