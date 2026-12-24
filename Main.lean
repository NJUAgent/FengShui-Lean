import FengShui

open FengShui

private def parseGender (s : String) : Option Audit.Gender :=
  match s.toLower with
  | "m" | "male" | "男" => some .male
  | "f" | "female" | "女" => some .female
  | _ => none

private def parseMountain (s : String) : Option Mountain24 :=
  XuanKong.allMountains.find? fun m => m.toChinese == s || m.pairName == s

private def parsePeriod (s : String) : Option Star :=
  match s.toNat? with
  | some n =>
      if h : 1 ≤ n ∧ n ≤ 9 then some ⟨n - 1, by omega⟩ else none
  | none => none

/-- 交互式单人/单宅跨流派审计模式。 -/
private def runQuery (year : Nat) (gender : Audit.Gender) (period : Star)
    (optMountain : Option Mountain24) : IO Unit := do
  let ming := Audit.mingGua gender year
  let mNum := Audit.mingNum gender year
  let grpName := if ming.isEastGroup then "东四命" else "西四命"
  IO.println "====================================================================="
  IO.println "  FengShui-Lean 个人排盘与跨流派形式化审计 (Lean 4 Verified Kernel)"
  IO.println "====================================================================="
  IO.println s!"  出生年份：{year} 年（{gender.toChinese}） | 命卦数：{mNum} -> {ming.toChinese}命（{grpName}）"
  IO.println s!"  目标元运：{period.toNat}运 | 规则底本：《沈氏玄空学》下卦 + 《八宅明镜》"
  IO.println ""

  if period == XuanKong.period9 then
    if ming.isEastGroup then
      IO.println "[跨流派审计 · 九运东四命]"
      IO.println "  * 正向开门（东四宅 + 正向八宅吉门 + 玄空无伏吟反吟）："
      IO.println "    结论：UNSAT（数学无解）"
      IO.println "    证明依据：定理 Audit.period9_east_frontDoor_impossible"
      IO.println "    原因：东四宅中仅坎/离正向吉（延年），但坎离轴六山在九运 100% 触发伏吟或反吟。"
      IO.println ""
      IO.println "  * 旁门破局最优解（定理 Audit.period9_east_sideDoor_exists，共 5 组）："
      IO.println "    （要求：东四宅 + 门位八宅四吉 + 玄空无伏反吟 + 门位向星收九紫/一白且避五黄）"
      for (m, d) in Audit.period9OptimalSideDoors ming do
        let c := XuanKong.buildChart XuanKong.period9 m
        let dp := Audit.starOfGua d
        let bz := daYouNianTable m.palaceGua d
        let tags := if c.specialTags.isEmpty then "" else " [" ++ String.intercalate "," c.specialTags ++ "]"
        IO.println s!"    - 坐向：{m.pairName}({c.pattern.toChinese}{tags}) | 建议开门：{d.directionName}（八宅:{bz.toChinese} | 玄空向星:{(c.waterAt dp).toNat}）"
    else
      IO.println "[跨流派审计 · 九运西四命]"
      IO.println "  * 正向开门黄金解（定理 Audit.period9_west_golden_exact，共 6 座）："
      IO.println "    （要求：西四宅 + 正向八宅生气大吉 + 无伏吟反吟 + 坐向无五黄煞）"
      for m in Audit.period9WestFrontGoldenList do
        let c := XuanKong.buildChart XuanKong.period9 m
        IO.println s!"    - 坐向：{m.pairName} | {c.pattern.toChinese} | 正向八宅：{(Audit.frontDoorStar m).toChinese}（大吉）"
      IO.println ""
      IO.println "  * 择宫开门（旁门）最优解（门位收八宅四吉 + 玄空九紫/一白旺向星 + 避五黄）："
      for (m, d) in Audit.period9OptimalSideDoors ming do
        let c := XuanKong.buildChart XuanKong.period9 m
        let dp := Audit.starOfGua d
        let bz := daYouNianTable m.palaceGua d
        let tags := if c.specialTags.isEmpty then "" else " [" ++ String.intercalate "," c.specialTags ++ "]"
        IO.println s!"    - 坐向：{m.pairName}({c.pattern.toChinese}{tags}) | 建议开门：{d.directionName}（八宅:{bz.toChinese} | 玄空向星:{(c.waterAt dp).toNat}）"
    IO.println ""

  match optMountain with
  | some m =>
    let c := XuanKong.buildChart period m
    let sitGua := m.palaceGua
    let faceGua := m.opposite.palaceGua
    let matchLife := if sitGua.isEastGroup == ming.isEastGroup then "相配（吉）" else "不相配（东西四冲突）"
    let fdStar := Audit.frontDoorStar m
    let fdAusp := if fdStar.isAuspicious then "吉" else "凶"
    let tags := if c.specialTags.isEmpty then "无" else String.intercalate "、" c.specialTags
    IO.println s!"[指定房屋细盘：{period.toNat}运 · {m.pairName}（{sitGua.toChinese}宅，{if sitGua.isEastGroup then "东四宅" else "西四宅"}）]"
    IO.println s!"  * 宅命匹配：{matchLife}"
    IO.println s!"  * 八宅正向（{faceGua.directionName}）：{fdStar.toChinese}（{fdAusp}）"
    IO.println s!"  * 玄空格局：{c.pattern.toChinese} | 特殊格局：{tags}"
    IO.println "  * 玄空九宫盘（山星/向星(运星)）："
    IO.println c.renderGrid
    let cAlt := Audit.buildChartWith .alwaysForward period m
    if cAlt != c then
      IO.println s!"  * [流派分歧提示] 若改用“五黄一律顺飞”派，此局将变为：{cAlt.pattern.toChinese}（{String.intercalate "、" cAlt.specialTags}）！"
  | none => pure ()

/-- 默认全套报告模式。 -/
private def runFullReport : IO Unit := do
  IO.println "====================================================================="
  IO.println "  FengShui-Lean 完整审计报告 (Step 1 + Step 2 + Step 3)"
  IO.println "====================================================================="
  IO.println ""

  IO.println "[1] 底层代数底座（洛书唯一性 & 八宅异或陪集）"
  IO.println "    - luoshu_unique        : 洛书在 D₄ 对称下是唯一 3×3 正规幻方 [已证]"
  IO.println "    - dayounian_eq_xor     : 64 条《大游年歌》= 3-bit XOR 异或公式 [已证]"
  IO.println "    - east_west_matching   : 东四/西四宅 = 商群 ℤ₂³ / ker(中⊕初) 的两个陪集 [已证]"
  IO.println "    - mingNum_matches_folk : 1900s/2000s 四套命卦口诀统一为单一模 9 公式 [已证]"
  IO.println "    - mingGua_west_majority: 每 9 年恰有 4 年东四命、5 年西四命（55.6%） [已证]"
  IO.println ""

  IO.println "[2] 玄空飞星 216 局（9运 × 24山）四大格局分布（定理 distribution_all_periods）"
  IO.println "    元运 | 旺山旺向 | 上山下水 | 双星会坐 | 双星会向"
  IO.println "    -----+----------+----------+----------+---------"
  for k in XuanKong.finList 9 do
    let c1 := XuanKong.countPatternInPeriod k .wangShanWangXiang
    let c2 := XuanKong.countPatternInPeriod k .shangShanXiaShui
    let c3 := XuanKong.countPatternInPeriod k .shuangXingHuiZuo
    let c4 := XuanKong.countPatternInPeriod k .shuangXingHuiXiang
    IO.println s!"    {Star.toNat k}运  |    {c1}    |    {c2}    |    {c3}    |    {c4}"
  IO.println ""

  IO.println "[3] 跨流派不可能定理（八宅 vs 玄空飞星，全由 Lean 4 内核验证）"
  IO.println "    (A) grandSlam_impossible_180_years :"
  IO.println "        180 年全 216 局中，“旺山旺向 + 全盘合十 + 无伏吟反吟 + 八宅正向吉门” 0 局（UNSAT）！"
  IO.println "    (B) period9_east_frontDoor_impossible :"
  IO.println "        九运（2024–2043）东四命无法同时满足“东四宅 + 正向八宅吉门 + 玄空无伏吟反吟”（UNSAT）。"
  IO.println "    (C) period9_heShi_vs_frontDoor :"
  IO.println "        九运全部 4 个全盘合十局（巽/巳/乾/亥）正向在八宅中必犯“祸害”凶星。"
  IO.println "    (D) sanBanGua_vs_bazhai :"
  IO.println "        180 年全部父母三般卦皆为西四宅（东四命零机会）；连珠三般卦正向恒犯“祸害”。"
  IO.println ""

  IO.println "[4] 九运（2024–2043）最优解清单"
  IO.println "  * 西四命正向黄金解（定理 period9_west_golden_exact，6 座）："
  for m in Audit.period9WestFrontGoldenList do
    let c := XuanKong.buildChart XuanKong.period9 m
    IO.println s!"    - {m.pairName} | {c.pattern.toChinese} | 正向：{(Audit.frontDoorStar m).toChinese}"
  IO.println "  * 东四命旁门破局解（定理 period9_east_sideDoor_exists，5 组）："
  for (m, d) in Audit.period9OptimalSideDoors .kan do
    let c := XuanKong.buildChart XuanKong.period9 m
    let dp := Audit.starOfGua d
    let bz := daYouNianTable m.palaceGua d
    IO.println s!"    - {m.pairName}({c.pattern.toChinese}) -> 旁门开 {d.directionName}（八宅:{bz.toChinese} | 玄空向星:{(c.waterAt dp).toNat}）"
  IO.println ""

  IO.println "[5] 全九运 180 年（216 局）“旺山旺向 + 全盘合十”二选一代价表（定理 wangHeShi_dilemma，共 8 局）"
  for (k, m) in Audit.allWangHeShi do
    let c := XuanKong.buildChart k m
    let fd := Audit.frontDoorStar m
    let cost := if fd == .jueMing then "代价：八宅正向【绝命大凶】" else "代价：玄空【全局反吟】"
    IO.println s!"    - {Star.toNat k}运 {m.pairName} | 正向:{fd.toChinese} | {String.intercalate "," c.specialTags}  ==>  {cost}"
  IO.println ""

  IO.println "[6] 流派分歧精确 Diff：沈氏“五黄随原山阴阳” vs “五黄一律顺飞”（定理 policy_diff_exact）"
  IO.println s!"    216 局总计：192 局一致，精确 {Audit.policyDiffCharts.length} 局发生分歧（且 100% 触发四大格局翻转）！"
  IO.println "    其中九运（2024–2043）分歧局（4 局）："
  for (k, m) in Audit.policyDiffCharts.filter fun p => p.1 == XuanKong.period9 do
    let c1 := Audit.buildChartWith .byOriginMountain k m
    let c2 := Audit.buildChartWith .alwaysForward k m
    IO.println s!"    - 九运 {m.pairName}：沈氏=[{c1.pattern.toChinese}, {String.intercalate "/" c1.specialTags}]  vs  一律顺飞=[{c2.pattern.toChinese}, {String.intercalate "/" c2.specialTags}]"
  IO.println ""
  IO.println "提示：支持个人交互查询，例如："
  IO.println "  lake env lean --run Main.lean -- query 2000 male 9 巽"
  IO.println "  lake env lean --run Main.lean -- query 1995 male 9 丑"

def main (args : List String) : IO Unit := do
  match args with
  | ["export-web"] =>
    IO.FS.createDirAll "web"
    IO.FS.writeFile "web/verified_data.js" ExportJson.renderVerifiedJs
    IO.println "Exported Lean 4 verified data -> web/verified_data.js"
  | "query" :: yearStr :: genderStr :: rest =>
    match yearStr.toNat?, parseGender genderStr with
    | some year, some gender =>
      let (period, optM) := match rest with
        | [] => (XuanKong.period9, none)
        | [pStr] =>
          match parsePeriod pStr with
          | some p => (p, none)
          | none   => (XuanKong.period9, parseMountain pStr)
        | pStr :: mStr :: _ =>
          ((parsePeriod pStr).getD XuanKong.period9, parseMountain mStr)
      runQuery year gender period optM
    | _, _ =>
      IO.println "参数错误。用法：lake env lean --run Main.lean -- query <出生年份> <male|female|男|女> [元运1-9] [坐山，如 子/巽/乾]"
  | _ =>
    runFullReport
