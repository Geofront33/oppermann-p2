import OppermannP2.Analytic.D9TerminalMomentGeometry
import OppermannP2.Analytic.D9CoarseProfiles1144

/-! One 13-channel density envelope for each group of adjacent Rosser levels
actually used by the two bands at heights 1144 and 1154. -/

namespace OppermannP2.D9Terminal.H1144

open Finset BrunBudget D9CoarseProfile

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def levelsByGroup : Array (Array ℕ) := #[
  #[148, 156, 164, 172, 176, 184, 192, 200, 208, 216, 224, 232, 240, 244, 252],
  #[260, 268, 276, 284, 292, 300, 308, 316, 324, 332, 340, 344, 352, 360, 368, 376, 384, 392, 400, 408, 416, 424, 432, 440, 448, 456, 460, 472, 476, 484, 492, 500, 508],
  #[516, 524, 532, 540, 548, 556, 564, 572, 580, 588, 596, 604, 612, 620, 628, 632, 640, 648, 656, 664, 672, 680, 688, 696, 704, 712, 720, 728, 736, 744, 748, 756, 760, 764],
  #[768, 772, 776, 780, 784, 788, 792, 796, 800, 804, 808, 812, 816, 820, 824, 828, 832, 836, 840, 844, 848, 852, 856, 860, 864, 868, 872, 876, 880, 884, 888, 892, 896, 900, 904, 908, 912, 916, 920, 924, 928, 932, 936, 940, 944, 948, 952, 956, 960, 964, 968, 972, 976, 980, 984, 988, 992, 996, 1000, 1004, 1008, 1012, 1016, 1020],
  #[1024, 1028, 1032, 1036, 1040, 1044, 1048, 1052, 1056, 1060, 1064, 1068, 1072, 1076, 1080, 1084, 1088, 1092, 1096, 1100, 1104, 1108, 1112, 1116, 1120, 1124, 1128, 1132, 1136, 1140, 1144, 1148, 1152, 1156, 1160, 1164, 1168, 1172, 1176, 1180, 1184, 1188, 1192, 1196, 1200, 1204, 1208, 1212, 1216, 1220, 1224, 1228, 1232, 1236, 1240, 1244, 1248, 1252, 1260, 1264, 1268, 1276],
  #[1280, 1284, 1288, 1292, 1300, 1304, 1308, 1312, 1320, 1324, 1328, 1332, 1340, 1344, 1348, 1352, 1360, 1364, 1368, 1372, 1380, 1384, 1388, 1392, 1400, 1404, 1408, 1412, 1420, 1424, 1428, 1432, 1436, 1444, 1448, 1452, 1456, 1464, 1468, 1472, 1476, 1480, 1488, 1492, 1496, 1500, 1508, 1512, 1516, 1520, 1524, 1532],
  #[1536, 1540, 1544, 1552, 1556, 1560, 1564, 1572, 1576, 1580, 1584, 1588, 1596, 1600, 1604, 1608, 1616, 1620, 1624, 1628, 1636, 1640, 1644, 1648, 1652, 1660, 1664, 1668, 1672, 1680, 1684, 1688, 1692, 1700, 1704, 1708, 1712, 1716, 1724, 1728, 1732, 1736, 1740, 1748, 1752, 1756, 1760, 1768, 1772, 1776, 1780, 1788],
  #[1792, 1796, 1800, 1804, 1812, 1816, 1820, 1824, 1832, 1836, 1840, 1844, 1848, 1856, 1860, 1864, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004]
]

private def densityByGroup : Array (Array ℕ) := #[
  #[2084383518, 15918277261, 61774056134, 169972315701, 373726918925, 698482355077, 1164513120368, 1804244389463, 2665399581702, 3792880371101, 5232558903987, 5479965952836, 5479965952836],
  #[638286037, 5037395300, 19747420346, 53634406629, 115831078736, 215209714226, 361961491424, 568126198590, 846451478408, 1207166932925, 1657624892831, 2203330585114, 2849797680541],
  #[161444218, 1293674418, 5066874931, 13675919638, 29520692028, 55042270724, 92817390667, 145633649160, 216394089639, 307610290162, 421557188818, 560509175773, 726781089323],
  #[73460075, 591945199, 2312726179, 6224121185, 13458471983, 25167243492, 42473947920, 66526955411, 98561643141, 139789377312, 191454572231, 254840391623, 331152967976],
  #[41760701, 335574481, 1312926875, 3537840302, 7640966506, 14266262856, 24070101245, 37742024386, 56006735017, 79526768788, 108942663306, 144911725540, 188084220446],
  #[26710083, 213806380, 835566795, 2253836858, 4874719934, 9105337105, 15353744926, 24053290827, 35675050807, 50663393428, 69448048213, 92454620453, 120081797553],
  #[11601879, 93050908, 363602837, 979004834, 2116013079, 3954529780, 6673091268, 10456325986, 15501315993, 21996358520, 30130399037, 40097671961, 52084220758],
  #[3766080, 29891551, 116760445, 314593698, 679703427, 1269311002, 2141315285, 3356589813, 4979784638, 7070821808, 9687929096, 12890371572, 16735816401]
]

def groupedDensity (g d : ℕ) : ℕ := ((densityByGroup[g]?.getD #[])[d]?.getD 0)

def terminalGroup (i : ℕ) : ℕ := level i / 256

private def groupHasLevel (j : ℕ) : Bool :=
  ((levelsByGroup[j/256]?.getD #[]).toList).contains j

private theorem grouping_checked :
    (List.range' 115 428).all (fun i => groupHasLevel (level i)) = true := by
  decide +kernel

private noncomputable def checkGroup (g : ℕ) : Bool :=
  (List.range 13).all (fun k => ((levelsByGroup[g]?.getD #[]).toList).all
    (fun j => decide (terminalSupportWord physicalProfile j (k+3) ≤ groupedDensity g k)))

private theorem envelopes_checked (g : Fin 8) : checkGroup g.val = true := by
  fin_cases g <;> decide +kernel

theorem terminal_group_lt {i : ℕ} (hi : i ∈ Ico 115 543) : terminalGroup i < 8 := by
  have checked := List.all_eq_true.mp grouping_checked i (List.mem_range'_1.mpr (mem_Ico.mp hi))
  unfold groupHasLevel terminalGroup at *
  by_contra! fail
  have none : levelsByGroup[level i / 256]? = none := Array.getElem?_eq_none (by simpa [levelsByGroup] using fail)
  simp [none] at checked

theorem terminal_group_dominates {i k : ℕ} (hi : i ∈ Ico 115 543) (hk : k < 13) :
    terminalSupportWord physicalProfile (level i) (k+3) ≤ groupedDensity (terminalGroup i) k := by
  have membership := List.all_eq_true.mp grouping_checked i (List.mem_range'_1.mpr (mem_Ico.mp hi))
  change ((levelsByGroup[terminalGroup i]?.getD #[]).toList).contains (level i) = true at membership
  have good := envelopes_checked ⟨terminalGroup i,terminal_group_lt hi⟩
  unfold checkGroup at good
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp good k (List.mem_range.mpr hk))
    (level i) (List.contains_iff_mem.mp membership))

#print axioms terminal_group_dominates

end OppermannP2.D9Terminal.H1144
