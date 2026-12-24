import FengShui.WuXingGanZhi
import FengShui.LuoShu
import FengShui.Audit

/-!
# Lean 4 Verified Data Exporter (`verified_data.js`)

将经 Lean 4 内核编译验证的全部有限结构（24山、八宅64表、9运×24山=216局星盘、
两种五黄策略差异、180年大满贯二选一代价表、九运最优解与全部定理清单）直接导出为
前端可直接加载的 `window.VERIFIED_FENGSHUI_DATA`，保证网页展示与 Lean 证明内核零偏差。
-/

namespace FengShui

namespace ExportJson

private def esc (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n"

private def jStr (s : String) : String := "\"" ++ esc s ++ "\""
private def jBool (b : Bool) : String := if b then "true" else "false"
private def jArr (xs : List String) : String := "[" ++ String.intercalate "," xs ++ "]"
private def jObj (kvs : List (String × String)) : String :=
  "{" ++ String.intercalate "," (kvs.map fun (k, v) => jStr k ++ ":" ++ v) ++ "}"

private def guaKey : Gua → String
  | .kan  => "kan"
  | .gen  => "gen"
  | .zhen => "zhen"
  | .xun  => "xun"
  | .li   => "li"
  | .kun  => "kun"
  | .dui  => "dui"
  | .qian => "qian"

private def guaBitsStr (g : Gua) : String :=
  let v := g.toBits
  let b2 := if v.getLsbD 2 then "1" else "0"
  let b1 := if v.getLsbD 1 then "1" else "0"
  let b0 := if v.getLsbD 0 then "1" else "0"
  b2 ++ b1 ++ b0

private def guaSymbol : Gua → String
  | .qian => "☰"
  | .dui  => "☱"
  | .li   => "☲"
  | .zhen => "☳"
  | .xun  => "☴"
  | .kan  => "☵"
  | .gen  => "☶"
  | .kun  => "☷"

private def starKey : BaZhaiStar → String
  | .fuWei   => "fuWei"
  | .shengQi => "shengQi"
  | .yanNian => "yanNian"
  | .tianYi  => "tianYi"
  | .huoHai  => "huoHai"
  | .liuSha  => "liuSha"
  | .wuGui   => "wuGui"
  | .jueMing => "jueMing"

private def patternKey : XuanKong.FourPattern → String
  | .wangShanWangXiang  => "wangShanWangXiang"
  | .shangShanXiaShui   => "shangShanXiaShui"
  | .shuangXingHuiZuo   => "shuangXingHuiZuo"
  | .shuangXingHuiXiang => "shuangXingHuiXiang"

private def exportGuas : String :=
  jArr (Gua.laterHeavenOrder.map fun g =>
    jObj [
      ("key", jStr (guaKey g)),
      ("name", jStr g.toChinese),
      ("symbol", jStr (guaSymbol g)),
      ("dir", jStr g.directionName),
      ("bits", jStr (guaBitsStr g)),
      ("luoShu", toString g.luoShuNum),
      ("isEast", jBool g.isEastGroup)
    ])

private def exportBaZhaiMatrix : String :=
  jObj (Gua.laterHeavenOrder.map fun m =>
    (guaKey m, jObj (Gua.laterHeavenOrder.map fun d =>
      let st := daYouNianTable m d
      (guaKey d, jObj [
        ("key", jStr (starKey st)),
        ("name", jStr st.toChinese),
        ("short", jStr st.toShort),
        ("auspicious", jBool st.isAuspicious),
        ("mask", jStr (
          let v := m.toBits ^^^ d.toBits
          let b2 := if v.getLsbD 2 then "1" else "0"
          let b1 := if v.getLsbD 1 then "1" else "0"
          let b0 := if v.getLsbD 0 then "1" else "0"
          b2 ++ b1 ++ b0
        ))
      ]))))

private def exportMountains : String :=
  jArr (XuanKong.allMountains.map fun m =>
    let fd := Audit.frontDoorStar m
    -- 顺时针中心角度：壬(0)=345°, 子(1)=0°, 癸(2)=15°, ..., 亥(23)=330°
    let centerDeg : Nat := (m.val * 15 + 345) % 360
    jObj [
      ("id", toString m.val),
      ("name", jStr m.toChinese),
      ("oppositeId", toString m.opposite.val),
      ("oppositeName", jStr m.opposite.toChinese),
      ("pairName", jStr m.pairName),
      ("palaceKey", jStr (guaKey m.palaceGua)),
      ("palaceName", jStr m.palaceGua.toChinese),
      ("palaceStar", toString m.palaceStar.toNat),
      ("oppositePalaceKey", jStr (guaKey m.opposite.palaceGua)),
      ("oppositePalaceStar", toString m.opposite.palaceStar.toNat),
      ("isEast", jBool m.palaceGua.isEastGroup),
      ("dragon", jStr m.dragon.toChinese),
      ("isYang", jBool m.isYang),
      ("centerDeg", toString centerDeg),
      ("frontDoorStar", jStr fd.toChinese),
      ("frontDoorKey", jStr (starKey fd)),
      ("frontDoorAuspicious", jBool fd.isAuspicious)
    ])

private def exportSingleChart (c : XuanKong.Chart) : String :=
  -- 按洛书宫数 1..9（index 0..8）导出每宫的 [山星, 向星, 运星]
  let palaces := jArr ((XuanKong.finList 9).map fun p =>
    jObj [
      ("palace", toString p.toNat),
      ("m", toString (c.mountainAt p).toNat),
      ("w", toString (c.waterAt p).toNat),
      ("y", toString (c.yunAt p).toNat)
    ])
  jObj [
    ("mCenter", toString c.mCenter.toNat),
    ("mForward", jBool c.mForward),
    ("wCenter", toString c.wCenter.toNat),
    ("wForward", jBool c.wForward),
    ("patternKey", jStr (patternKey c.pattern)),
    ("pattern", jStr c.pattern.toChinese),
    ("tags", jArr (c.specialTags.map jStr)),
    ("noGlobalFuFanYin", jBool (decide (Audit.noGlobalFuFanYin c))),
    ("noFiveOnAxis", jBool (decide (Audit.noFiveYellowOnAxis c))),
    ("isAnyHeShi", jBool (decide (Audit.isAnyHeShi c))),
    ("palaces", palaces)
  ]

private def exportChartsAll : String :=
  jArr ((XuanKong.finList 9).map fun k =>
    jArr (XuanKong.allMountains.map fun m =>
      let cShen := Audit.buildChartWith .byOriginMountain k m
      let cFwd  := Audit.buildChartWith .alwaysForward k m
      jObj [
        ("period", toString k.toNat),
        ("mountainId", toString m.val),
        ("shen", exportSingleChart cShen),
        ("alwaysForward", exportSingleChart cFwd),
        ("policyDiff", jBool (cShen != cFwd))
      ]))

private def exportPeriodStats : String :=
  jArr ((XuanKong.finList 9).map fun k =>
    jObj [
      ("period", toString k.toNat),
      ("wangShanWangXiang", toString (XuanKong.countPatternInPeriod k .wangShanWangXiang)),
      ("shangShanXiaShui", toString (XuanKong.countPatternInPeriod k .shangShanXiaShui)),
      ("shuangXingHuiZuo", toString (XuanKong.countPatternInPeriod k .shuangXingHuiZuo)),
      ("shuangXingHuiXiang", toString (XuanKong.countPatternInPeriod k .shuangXingHuiXiang))
    ])

private def exportWangHeShi : String :=
  jArr (Audit.allWangHeShi.map fun (k, m) =>
    let c := XuanKong.buildChart k m
    let fd := Audit.frontDoorStar m
    jObj [
      ("period", toString k.toNat),
      ("mountainId", toString m.val),
      ("pairName", jStr m.pairName),
      ("frontDoorStar", jStr fd.toChinese),
      ("tags", jArr (c.specialTags.map jStr)),
      ("cost", jStr (if fd == .jueMing then "八宅正向【绝命大凶】" else "玄空【全局反吟】"))
    ])

private def exportPolicyDiffs : String :=
  jArr (Audit.policyDiffCharts.map fun (k, m) =>
    let c1 := Audit.buildChartWith .byOriginMountain k m
    let c2 := Audit.buildChartWith .alwaysForward k m
    jObj [
      ("period", toString k.toNat),
      ("mountainId", toString m.val),
      ("pairName", jStr m.pairName),
      ("shenPattern", jStr c1.pattern.toChinese),
      ("shenTags", jArr (c1.specialTags.map jStr)),
      ("fwdPattern", jStr c2.pattern.toChinese),
      ("fwdTags", jArr (c2.specialTags.map jStr))
    ])

private def exportSideDoors (ming : Gua) : String :=
  jArr ((Audit.period9OptimalSideDoors ming).map fun (m, d) =>
    let c := XuanKong.buildChart XuanKong.period9 m
    let dp := Audit.starOfGua d
    let bz := daYouNianTable m.palaceGua d
    jObj [
      ("mountainId", toString m.val),
      ("pairName", jStr m.pairName),
      ("pattern", jStr c.pattern.toChinese),
      ("tags", jArr (c.specialTags.map jStr)),
      ("doorKey", jStr (guaKey d)),
      ("doorName", jStr d.directionName),
      ("bazhaiStar", jStr bz.toChinese),
      ("waterStar", toString (c.waterAt dp).toNat),
      ("mountainStar", toString (c.mountainAt dp).toNat)
    ])

private def exportMingTable : String :=
  -- 导出 year % 9 = 0..8 对应男女命卦（由 mingGua_period_9 保证周期严格为 9）
  jObj [
    ("male", jArr ((XuanKong.finList 9).map fun r =>
      let g := Audit.mingGua .male r.val
      jObj [
        ("mod9", toString r.val),
        ("num", toString (Audit.mingNum .male r.val)),
        ("guaKey", jStr (guaKey g)),
        ("guaName", jStr g.toChinese),
        ("isEast", jBool g.isEastGroup)
      ])),
    ("female", jArr ((XuanKong.finList 9).map fun r =>
      let g := Audit.mingGua .female r.val
      jObj [
        ("mod9", toString r.val),
        ("num", toString (Audit.mingNum .female r.val)),
        ("guaKey", jStr (guaKey g)),
        ("guaName", jStr g.toChinese),
        ("isEast", jBool g.isEastGroup)
      ]))
  ]

private def exportWuXing : String :=
  let elems : List WuXing := [.wood, .fire, .earth, .metal, .water]
  jArr (elems.map fun x =>
    jObj [
      ("name", jStr x.toChinese),
      ("sheng", jStr x.shengNext.toChinese),
      ("ke", jStr x.keNext.toChinese),
      ("tongguan", jStr x.shengNext.toChinese)
    ])

private def exportTheorems : String :=
  let rows : List (String × String × String × String) := [
    ("WuXingGanZhi.lean", "WuXing.tongguan_unique", "propext, Quot.sound", "五行相克必存在唯一通关五行（贪生忘克）"),
    ("WuXingGanZhi.lean", "jiazi_bijective_same_polarity", "propext, Classical.choice, Quot.sound", "六十甲子阳干永配阳支，与 Fin 60 显式双射"),
    ("WuXingGanZhi.lean", "liuChong_liuHe_comm", "propext, Quot.sound", "地支六冲与六合在 D₁₂ 群上可交换"),
    ("LuoShu.lean", "luoshu_unique", "propext, Classical.choice, Quot.sound", "洛书在正方形 8 种对称（D₄）下是唯一 3×3 正规幻方"),
    ("BaZhai.lean", "dayounian_eq_xor", "propext, Quot.sound", "64 条传统《大游年歌》逐点等价于 3-bit XOR 异或公式"),
    ("BaZhai.lean", "auspicious_masks_subgroup", "propext, Quot.sound", "四吉星掩码构成 ℤ₂³ 的 4 阶子群 ker(中⊕初)"),
    ("BaZhai.lean", "east_west_matching", "propext, Quot.sound", "东四宅/西四宅即商群 ℤ₂³/H 的两个陪集"),
    ("Mountain24.lean", "isYang_eq_formula", "无公理依赖（Pure）", "24山三元龙阴阳表 = xor(洛书宫数为偶, 地元龙)"),
    ("XuanKong.lean", "pattern_iff_locations", "propext, Quot.sound", "216 局四大格局与 (山盘顺逆, 向盘顺逆) 充要等价"),
    ("XuanKong.lean", "period9_no_wangShanWangXiang", "propext, Quot.sound", "九运（2024–2043）零旺山旺向、零上山下水（12会坐+12会向）"),
    ("XuanKong.lean", "distribution_all_periods", "propext, Quot.sound", "全九运 216 局四大格局严格四等分（各 54 局）"),
    ("XuanKong.lean", "heShi_mountain_iff", "无公理依赖（Pure）", "全盘山运合十 ⇔ 山盘逆飞且中宫山+运=10"),
    ("XuanKong.lean", "no_mountain_water_heShi", "propext, Quot.sound", "216 局下卦中永不存在全盘山向合十"),
    ("XuanKong.lean", "fumu_implies_shangShanXiaShui", "propext, Quot.sound", "全局父母三般卦必伴上山下水，且只生于坤艮轴"),
    ("XuanKong.lean", "lianzhu_implies_shangShanXiaShui", "propext, Quot.sound", "全局连珠三般卦必伴上山下水，且只生于巽乾轴"),
    ("XuanKong.lean", "mountain_fuYin_iff / fanYin_iff", "无公理依赖（Pure）", "全局伏吟 ⇔ 五黄入中顺飞；全局反吟 ⇔ 五黄入中逆飞"),
    ("XuanKong.lean", "shen_classics_verified", "propext, Quot.sound", "《沈氏玄空学》八大经典标杆星盘 100% 回归核验"),
    ("Audit.lean", "mingNum_matches_folk", "propext, Quot.sound", "1900s/2000s 四套民间命卦口诀统一为单一模 9 公式"),
    ("Audit.lean", "mingGua_west_majority", "propext, Quot.sound", "因五寄坤/艮，每 9 年恰有 4 年东四命、5 年西四命（55.6%）"),
    ("Audit.lean", "grandSlam_impossible_180_years", "propext, Quot.sound", "180 年全 216 局零“大满贯局”（旺山旺向+合十+无伏反吟+八宅正向吉 = 0）"),
    ("Audit.lean", "wangHeShi_dilemma", "propext, Quot.sound", "全部 8 局旺山旺向+合十必二选一付出“全局反吟”或“正向绝命”代价"),
    ("Audit.lean", "period9_east_frontDoor_impossible", "propext, Quot.sound", "九运东四命正向开门数学无解（UNSAT）"),
    ("Audit.lean", "period9_heShi_vs_frontDoor", "propext, Quot.sound", "九运全部 4 个合十局正向在八宅中必犯“祸害”凶星"),
    ("Audit.lean", "period9_west_golden_exact", "propext, Quot.sound", "九运西四命正向黄金解精确为艮坤轴 6 座（3旺财+3旺丁）"),
    ("Audit.lean", "period9_east_sideDoor_exists", "propext, Quot.sound", "九运东四命旁门破局精确存在 5 组解（震/巽宅）"),
    ("Audit.lean", "policy_diff_exact", "propext, Quot.sound", "沈氏五黄随原山 vs 一律顺飞：192 局一致、24 局翻转格局（九运 4 局）")
  ]
  jArr (rows.map fun (file, name, axioms, desc) =>
    jObj [
      ("file", jStr file),
      ("name", jStr name),
      ("axioms", jStr axioms),
      ("desc", jStr desc)
    ])

/-- 生成完整 `window.VERIFIED_FENGSHUI_DATA = ...;` 文件内容。 -/
def renderVerifiedJs : String :=
  let payload := jObj [
    ("meta", jObj [
      ("leanVersion", jStr "Lean 4.14.0 (Zero external deps, Zero sorry)"),
      ("spec", jStr "《沈氏玄空学》下卦 + 《八宅明镜》大游年")
    ]),
    ("luoShu", jArr [
      jArr [toString luoShu.a00, toString luoShu.a01, toString luoShu.a02],
      jArr [toString luoShu.a10, toString luoShu.a11, toString luoShu.a12],
      jArr [toString luoShu.a20, toString luoShu.a21, toString luoShu.a22]
    ]),
    ("wuxing", exportWuXing),
    ("guas", exportGuas),
    ("bazhaiMatrix", exportBaZhaiMatrix),
    ("mountains", exportMountains),
    ("periodStats", exportPeriodStats),
    ("charts", exportChartsAll),
    ("wangHeShiDilemma", exportWangHeShi),
    ("policyDiffs", exportPolicyDiffs),
    ("period9WestGoldenIds", jArr (Audit.period9WestFrontGoldenList.map fun m => toString m.val)),
    ("period9EastSideDoors", exportSideDoors .kan),
    ("period9WestSideDoors", exportSideDoors .qian),
    ("mingTable", exportMingTable),
    ("theorems", exportTheorems)
  ]
  "// AUTO-GENERATED BY LEAN 4 VERIFIED KERNEL (FengShui.ExportJson)\n" ++
  "// Do not edit manually; regenerate via: lake env lean --run Main.lean -- export-web\n" ++
  "window.VERIFIED_FENGSHUI_DATA = " ++ payload ++ ";\n"

end ExportJson

end FengShui
