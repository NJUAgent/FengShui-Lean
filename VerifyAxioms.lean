import FengShui

/-!
# Full Axiom Audit (`VerifyAxioms.lean`)

Run `lake env lean VerifyAxioms.lean` to inspect the exact Lean 4 axiom dependencies
of every headline theorem across all six modules.

Expected result: zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`,
and zero custom axioms — only Lean's standard axioms (`propext`, `Quot.sound`,
and occasionally `Classical.choice`), or no axioms at all.
-/

-- Step 1: WuXing, GanZhi, Luo Shu, BaZhai
#print axioms FengShui.WuXing.complete_partition
#print axioms FengShui.WuXing.relations_disjoint
#print axioms FengShui.WuXing.tongguan_unique
#print axioms FengShui.jiazi_same_polarity
#print axioms FengShui.jiazi_bijective_same_polarity
#print axioms FengShui.liuChong_liuHe_comm
#print axioms FengShui.luoShu_is_magic
#print axioms FengShui.center_eq_5
#print axioms FengShui.all_corners_even
#print axioms FengShui.luoshu_unique
#print axioms FengShui.dayounian_eq_xor
#print axioms FengShui.bazhai_symmetric
#print axioms FengShui.bazhai_bijective
#print axioms FengShui.auspicious_masks_subgroup
#print axioms FengShui.east_west_matching

-- Step 2: 24 Mountains & Xuan Kong Flying Stars (216 charts)
#print axioms FengShui.Mountain24.isYang_eq_formula
#print axioms FengShui.Mountain24.opposite_palace_heShi
#print axioms FengShui.Mountain24.opposite_same_polarity
#print axioms FengShui.XuanKong.mountain_reigning_palace
#print axioms FengShui.XuanKong.water_reigning_palace
#print axioms FengShui.XuanKong.pattern_iff_locations
#print axioms FengShui.XuanKong.period9_no_wangShanWangXiang
#print axioms FengShui.XuanKong.period1_no_wangShanWangXiang
#print axioms FengShui.XuanKong.period5_no_shuangXing
#print axioms FengShui.XuanKong.distribution_all_periods
#print axioms FengShui.XuanKong.heShi_mountain_iff
#print axioms FengShui.XuanKong.heShi_water_iff
#print axioms FengShui.XuanKong.no_mountain_water_heShi
#print axioms FengShui.XuanKong.fumu_implies_shangShanXiaShui
#print axioms FengShui.XuanKong.lianzhu_implies_shangShanXiaShui
#print axioms FengShui.XuanKong.period9_no_sanBanGua
#print axioms FengShui.XuanKong.mountain_fuYin_iff
#print axioms FengShui.XuanKong.mountain_fanYin_iff
#print axioms FengShui.XuanKong.shen_classics_verified

-- Step 3: Cross-School Formal Audit & Impossibility Theorems
#print axioms FengShui.Audit.mingNum_matches_folk
#print axioms FengShui.Audit.mingGua_period_9
#print axioms FengShui.Audit.mingGua_west_majority
#print axioms FengShui.Audit.bazhai_frontDoor_by_axis
#print axioms FengShui.Audit.grandSlam_impossible_180_years
#print axioms FengShui.Audit.wangHeShi_dilemma
#print axioms FengShui.Audit.period9_east_frontDoor_impossible
#print axioms FengShui.Audit.period9_heShi_vs_frontDoor
#print axioms FengShui.Audit.sanBanGua_vs_bazhai
#print axioms FengShui.Audit.period9_west_golden_exact
#print axioms FengShui.Audit.period9_east_sideDoor_exists
#print axioms FengShui.Audit.policy_diff_exact
