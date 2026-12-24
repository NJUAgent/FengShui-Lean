import FengShui.XuanKong

/-!
# 跨流派形式化审计与不可能定理（Cross-School Audit & Impossibility Theorems）

本文件将 **八宅派（《八宅明镜》）** 与 **玄空飞星（《沈氏玄空学》下卦）** 联合建模在同一个
24 山坐向与九宫方位空间上，用 Lean 4 内核完成五项形式化审计：

1. **命卦公式统一证明**（`mingNum_matches_folk`, `mingGua_west_majority`）：
   证明民间流传的 1900 年代与 2000 年代两套分世纪命卦口诀等价于同一条通用模 9 公式；
   并证明因“五寄坤/艮”同落西四，每连续 9 年中恰有 4 年东四命、5 年西四命（55.6%）。
2. **【180 年大满贯不可能定理】**（`grandSlam_impossible_180_years`, `wangHeShi_dilemma`）：
   在三元九运 180 年全部 216 局下卦中，**不存在哪怕 1 座坐向**能同时满足
   “玄空旺山旺向 + 全盘合十 + 无全局伏吟反吟 + 八宅正向四吉星”！
   全部 8 局“旺山旺向 + 全盘合十”必须二选一付出代价：要么承受玄空全局反吟（2/8运丑未轴，4局），
   要么承受八宅正向绝命大凶（4/6运甲庚轴，4局）。
3. **九运（2024–2043）跨流派不可能定理**：
   - `period9_east_frontDoor_impossible`：东四命无法同时满足“东四宅 + 正向八宅吉门 + 玄空无伏吟反吟”；
   - `period9_heShi_vs_frontDoor`：九运全部 4 个全盘合十局正向在八宅中必犯“祸害”凶星；
   - `sanBanGua_vs_bazhai`：180 年内父母三般卦必为西四宅（东四命零机会），连珠三般卦正向恒犯“祸害”。
4. **九运精确最优解空间**：西四命正向黄金解（6 座）与东四命旁门破局解（5 组）。
5. **流派规则分歧精确 Diff**（`policy_diff_exact`）：
   形式化对比“五黄入中随原山阴阳（沈氏主流）”与“五黄一律顺飞”两派：
   216 局中 192 局一致、精确 24 局分歧（100% 触发四大格局翻转），其中九运分歧精确为子/癸/午/丁 4 局。
-/

namespace FengShui

namespace Audit

/-! ## 1. 八宅命卦通用公式（Ming Gua） -/

inductive Gender where
  | male
  | female
  deriving DecidableEq, Repr, Inhabited

def Gender.toChinese : Gender → String
  | .male   => "男"
  | .female => "女"

/-- 洛书宫数 `1..9` 转八卦（处理“五寄坤/五寄艮”）。 -/
def guaOfMingNum (g : Gender) (n : Nat) : Gua :=
  match n with
  | 1 => .kan
  | 2 => .kun
  | 3 => .zhen
  | 4 => .xun
  | 5 => match g with | .male => .kun | .female => .gen
  | 6 => .qian
  | 7 => .dui
  | 8 => .gen
  | _ => .li

/-- 通用命卦数字公式（适用于任意公元年份，立春为界）：
- 男命：`r = (11 - (year % 9)) % 9`，余 0 视作 9；
- 女命：`r = (year % 9 + 4) % 9`，余 0 视作 9。 -/
def mingNum (g : Gender) (year : Nat) : Nat :=
  let r := match g with
    | .male   => (11 - (year % 9)) % 9
    | .female => (year % 9 + 4) % 9
  if r == 0 then 9 else r

/-- 由性别与出生年份计算八宅命卦。 -/
def mingGua (g : Gender) (year : Nat) : Gua :=
  guaOfMingNum g (mingNum g year)

def folkMale1900s (yy : Nat) : Nat :=
  let r := (100 - yy) % 9; if r == 0 then 9 else r

def folkMale2000s (yy : Nat) : Nat :=
  let r := (99 - yy) % 9; if r == 0 then 9 else r

def folkFemale1900s (yy : Nat) : Nat :=
  let r := (yy + 5) % 9; if r == 0 then 9 else r

def folkFemale2000s (yy : Nat) : Nat :=
  let r := (yy + 6) % 9; if r == 0 then 9 else r

/-- **定理 1（分世纪口诀统一性定理）**：
1900s 与 2000s 民间流传的四套不同命卦口诀，全都是同一条通用模 9 公式的特例。 -/
theorem mingNum_matches_folk (yy : Nat) (hyy : yy < 100) :
    mingNum .male   (1900 + yy) = folkMale1900s yy ∧
    mingNum .male   (2000 + yy) = folkMale2000s yy ∧
    mingNum .female (1900 + yy) = folkFemale1900s yy ∧
    mingNum .female (2000 + yy) = folkFemale2000s yy := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mingNum, folkMale1900s]
    have h : (11 - (1900 + yy) % 9) % 9 = (100 - yy) % 9 := by omega
    rw [h]
  · simp only [mingNum, folkMale2000s]
    have h : (11 - (2000 + yy) % 9) % 9 = (99 - yy) % 9 := by omega
    rw [h]
  · simp only [mingNum, folkFemale1900s]
    have h : ((1900 + yy) % 9 + 4) % 9 = (yy + 5) % 9 := by omega
    rw [h]
  · simp only [mingNum, folkFemale2000s]
    have h : ((2000 + yy) % 9 + 4) % 9 = (yy + 6) % 9 := by omega
    rw [h]

/-- 命卦严格以 9 年为周期循环。 -/
theorem mingGua_period_9 (g : Gender) (year : Nat) :
    mingGua g (year + 9) = mingGua g year := by
  simp only [mingGua, mingNum]
  have h : (year + 9) % 9 = year % 9 := by omega
  rw [h]

private theorem list_filter_congr {α : Type} {p q : α → Bool} :
    ∀ l : List α, (∀ x, p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | a :: t, h => by simp [List.filter, h a, list_filter_congr t h]

/-- **定理 2（西四命多数定理）**：
因中宫 5 无论男女（男寄坤、女寄艮）均归入西四命，每连续 9 年中恰有 4 年东四命、5 年西四命（55.6% 为西四命）。 -/
theorem mingGua_west_majority (g : Gender) (base : Nat) :
    let yrs := ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).map (base + ·)
    (yrs.filter fun y => (mingGua g y).isEastGroup).length = 4 ∧
    (yrs.filter fun y => !(mingGua g y).isEastGroup).length = 5 := by
  have hfin : ∀ r : Fin 9,
      let yrs := ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).map (r.val + ·)
      (yrs.filter fun y => (mingGua g y).isEastGroup).length = 4 ∧
      (yrs.filter fun y => !(mingGua g y).isEastGroup).length = 5 := by
    cases g <;> intro r <;> revert r <;> decide
  have hmod_eq : ∀ i : Nat,
      (mingGua g (base + i)).isEastGroup = (mingGua g (base % 9 + i)).isEastGroup := by
    intro i
    simp only [mingGua, mingNum]
    have h : (base + i) % 9 = (base % 9 + i) % 9 := by omega
    rw [h]
  have hstep := hfin ⟨base % 9, Nat.mod_lt _ (by decide)⟩
  dsimp only at hstep ⊢
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map] at hstep ⊢
  have h1 := list_filter_congr ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat)
    (p := (fun y => (mingGua g y).isEastGroup) ∘ (base + ·))
    (q := (fun y => (mingGua g y).isEastGroup) ∘ (base % 9 + ·))
    (fun i => hmod_eq i)
  have h2 := list_filter_congr ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat)
    (p := (fun y => !(mingGua g y).isEastGroup) ∘ (base + ·))
    (q := (fun y => !(mingGua g y).isEastGroup) ∘ (base % 9 + ·))
    (fun i => congrArg (!·) (hmod_eq i))
  exact ⟨by rw [h1]; exact hstep.1, by rw [h2]; exact hstep.2⟩

/-! ## 2. 八宅“正向开门”结构与玄空冲突判定 -/

/-- 八宅正向开门（以向宫作为大门方位）所得游年星。 -/
def frontDoorStar (m : Mountain24) : BaZhaiStar :=
  daYouNianTable m.palaceGua m.opposite.palaceGua

/-- **定理 3（八宅正向开门轴分类定理）**：
- 坎离轴（东四宅）→ 延年（吉）
- 艮坤轴（西四宅）→ 生气（大吉）
- 震兑轴（跨东西）→ 绝命（大凶）
- 巽乾轴（跨东西）→ 祸害（凶） -/
theorem bazhai_frontDoor_by_axis (m : Mountain24) :
    (m.palaceGua = .kan  ∨ m.palaceGua = .li   → frontDoorStar m = .yanNian) ∧
    (m.palaceGua = .gen  ∨ m.palaceGua = .kun  → frontDoorStar m = .shengQi) ∧
    (m.palaceGua = .zhen ∨ m.palaceGua = .dui  → frontDoorStar m = .jueMing) ∧
    (m.palaceGua = .xun  ∨ m.palaceGua = .qian → frontDoorStar m = .huoHai) := by
  revert m; decide

/-- 玄空星盘无全局伏吟、无全局反吟。 -/
abbrev noGlobalFuFanYin (c : XuanKong.Chart) : Prop :=
  ¬ XuanKong.isMountainFuYin c ∧
  ¬ XuanKong.isWaterFuYin c ∧
  ¬ XuanKong.isMountainFanYin c ∧
  ¬ XuanKong.isWaterFanYin c

/-- 玄空坐宫与向宫的山星、向星皆不遇五黄煞（5）。 -/
abbrev noFiveYellowOnAxis (c : XuanKong.Chart) : Prop :=
  let sit := c.sitting.palaceStar
  let opp := c.sitting.opposite.palaceStar
  c.mountainAt sit ≠ Star.center ∧ c.waterAt sit ≠ Star.center ∧
  c.mountainAt opp ≠ Star.center ∧ c.waterAt opp ≠ Star.center

/-- 全盘合十（山运合十或向运合十）。 -/
abbrev isAnyHeShi (c : XuanKong.Chart) : Prop :=
  XuanKong.isHeShiMountain c ∨ XuanKong.isHeShiWater c

/-! ## 3. 核心跨流派“不可能定理” -/

/-- **【终极定理 A】180 年全九运（216 局）“超级大满贯”不可能定理**：
在全部 9 运 × 24 山 = 216 局下卦中，**不存在哪怕 1 座坐向**同时满足：
1. 玄空旺山旺向（丁财两旺）；
2. 玄空全盘合十（山运或向运合十）；
3. 玄空无全局伏吟、无全局反吟；
4. 八宅正向开门落四吉星！ -/
theorem grandSlam_impossible_180_years (k : Star) (m : Mountain24) :
    let c := XuanKong.buildChart k m
    ¬ (XuanKong.isWangShanWangXiang c ∧
       isAnyHeShi c ∧
       noGlobalFuFanYin c ∧
       (frontDoorStar m).isAuspicious = true) := by
  revert k m; decide

/-- 全部 216 局中满足“旺山旺向 + 全盘合十”的 8 局列表。 -/
def allWangHeShi : List (Star × Mountain24) :=
  (XuanKong.finList 9).flatMap fun k =>
    (XuanKong.allMountains.filter fun m =>
      let c := XuanKong.buildChart k m
      decide (XuanKong.isWangShanWangXiang c ∧ isAnyHeShi c)).map fun m => (k, m)

/-- **【终极定理 A 推论】“旺山旺向 + 全盘合十”二选一代价定理**：
全 180 年中仅有 8 局同时具备“旺山旺向 + 全盘合十”，且每一局都必须二选一付出惨重代价：
- 要么触发**玄空全局反吟**（2运/8运 丑未轴，4 局）；
- 要么触发**八宅正向绝命大凶**（4运/6运 甲庚轴，4 局）！ -/
theorem wangHeShi_dilemma :
    allWangHeShi.length = 8 ∧
    ∀ p ∈ allWangHeShi,
      let c := XuanKong.buildChart p.1 p.2
      (XuanKong.isMountainFanYin c ∨ XuanKong.isWaterFanYin c) ∨
      frontDoorStar p.2 = .jueMing := by
  decide

/-- **【高潮定理 B】九运（2024–2043）东四命正向开门不可能定理**：
在下元九运中，对于任意**东四命**屋主，**不存在任何一座坐山**能够同时满足：
1. 八宅宅命相配（东四宅）；
2. 正向开门落八宅四吉星；
3. 九运玄空星盘无全局伏吟、无全局反吟！

数学根源：东四宅仅坎、离二宅正向落吉星（延年），而坎离轴 6 山在九运 100% 遇五黄入中触发伏吟/反吟。 -/
theorem period9_east_frontDoor_impossible (ming : Gua) (hm : ming.isEastGroup = true)
    (m : Mountain24) :
    ¬ (m.palaceGua.isEastGroup = ming.isEastGroup ∧
       (frontDoorStar m).isAuspicious = true ∧
       noGlobalFuFanYin (XuanKong.buildChart XuanKong.period9 m)) := by
  cases ming <;> simp [Gua.isEastGroup] at hm <;> revert m <;> decide

/-- **【高潮定理 C】九运“全盘合十”与“八宅正向吉门”不相容定理**：
在九运中，凡是具备全盘合十的 4 个山向（巽/巳/乾/亥），其正向在八宅派中**必犯“祸害”凶星**！ -/
theorem period9_heShi_vs_frontDoor (m : Mountain24)
    (h : isAnyHeShi (XuanKong.buildChart XuanKong.period9 m)) :
    frontDoorStar m = .huoHai ∧ (frontDoorStar m).isAuspicious = false := by
  revert m h; decide

/-- **【高潮定理 D】全九运 180 年三般卦与八宅冲突定理**：
1. 全部 216 局中，所有全局父母三般卦必属西四宅（且正向恒为生气大吉），故东四命 180 年内零宅命相配之父母三般卦；
2. 全部 216 局中，所有全局连珠三般卦正向在八宅派中恒犯“祸害”凶星！ -/
theorem sanBanGua_vs_bazhai (k : Star) (m : Mountain24) :
    (XuanKong.isFuMuSanBanGua (XuanKong.buildChart k m) →
      m.palaceGua.isEastGroup = false ∧ frontDoorStar m = .shengQi) ∧
    (XuanKong.isLianZhuSanBanGua (XuanKong.buildChart k m) →
      frontDoorStar m = .huoHai) := by
  revert k m; decide

/-! ## 4. 九运精确最优解空间（西四命正向黄金解 + 东四命旁门破局解） -/

/-- 西四命九运“正向黄金解”条件：
西四宅 + 正向八宅四吉星 + 无伏吟反吟 + 坐向无五黄煞。 -/
abbrev isPeriod9WestFrontGolden (m : Mountain24) : Prop :=
  let c := XuanKong.buildChart XuanKong.period9 m
  m.palaceGua.isEastGroup = false ∧
  (frontDoorStar m).isAuspicious = true ∧
  noGlobalFuFanYin c ∧
  noFiveYellowOnAxis c

def period9WestFrontGoldenList : List Mountain24 :=
  XuanKong.allMountains.filter fun m => decide (isPeriod9WestFrontGolden m)

/-- **定理 4（九运西四命正向黄金解完备刻画）**：
满足全部四项条件的坐山不多不少恰好 6 座（艮坤轴全员：丑、艮、寅、未、坤、申），
其中 3 座双星会向（旺财：丑/坤/申）、3 座双星会坐（旺丁：艮/寅/未）。 -/
theorem period9_west_golden_exact :
    period9WestFrontGoldenList =
      [Mountain24.chou, Mountain24.gen, Mountain24.yin,
       Mountain24.wei, Mountain24.kun, Mountain24.shen] ∧
    (period9WestFrontGoldenList.filter fun m =>
      (XuanKong.buildChart XuanKong.period9 m).pattern == .shuangXingHuiXiang).length = 3 ∧
    (period9WestFrontGoldenList.filter fun m =>
      (XuanKong.buildChart XuanKong.period9 m).pattern == .shuangXingHuiZuo).length = 3 := by
  decide

/-- 洛书宫位（由外八卦反查 `Star`）。 -/
def starOfGua : Gua → Star
  | .kan  => ⟨0, by decide⟩
  | .kun  => ⟨1, by decide⟩
  | .zhen => ⟨2, by decide⟩
  | .xun  => ⟨3, by decide⟩
  | .qian => ⟨5, by decide⟩
  | .dui  => ⟨6, by decide⟩
  | .gen  => ⟨7, by decide⟩
  | .li   => ⟨8, by decide⟩

/-- 择宫开门（允许开旁门/城门）审计条件（九运）：
1. 宅命相配（同属东四或西四）；
2. 开门宫 `door` 落八宅四吉星；
3. 玄空无全局伏吟、无全局反吟；
4. 开门宫 `door` 上玄空向星为当令九紫（`9`）或未来生气一白（`1`），且该宫山向皆不犯五黄煞（`5`）。 -/
abbrev isPeriod9SideDoorOptimal (ming : Gua) (m : Mountain24) (door : Gua) : Prop :=
  let c := XuanKong.buildChart XuanKong.period9 m
  let dp := starOfGua door
  m.palaceGua.isEastGroup = ming.isEastGroup ∧
  (daYouNianTable m.palaceGua door).isAuspicious = true ∧
  noGlobalFuFanYin c ∧
  ((c.waterAt dp).toNat = 9 ∨ (c.waterAt dp).toNat = 1) ∧
  c.mountainAt dp ≠ Star.center ∧ c.waterAt dp ≠ Star.center

/-- 搜索给定命卦在九运下的全部“择宫开门”最优 `(坐山, 开门方位)` 方案。 -/
def period9OptimalSideDoors (ming : Gua) : List (Mountain24 × Gua) :=
  XuanKong.allMountains.flatMap fun m =>
    (Gua.laterHeavenOrder.filter fun d => decide (isPeriod9SideDoorOptimal ming m d)).map fun d =>
      (m, d)

/-- **定理 5（九运东四命旁门破局存在性定理）**：
虽然东四命在九运下“正向开门”被证明绝对无解，但若允许择宫开旁门（收八宅四吉 + 玄空一白/九紫旺向星 + 避伏吟反吟与五黄），
则精准存在 **5 组可行破局方案**（集中在震宅卯/乙山与巽宅辰山，其中卯山酉向/乙山辛向开巽门可得“延年 + 一白未来生气”！）。 -/
theorem period9_east_sideDoor_exists (ming : Gua) (hm : ming.isEastGroup = true) :
    (period9OptimalSideDoors ming).length = 5 ∧
    ∀ p ∈ period9OptimalSideDoors ming, p.1.palaceGua = .zhen ∨ p.1.palaceGua = .xun := by
  cases ming <;> simp [Gua.isEastGroup] at hm <;> decide

/-! ## 5. 流派规则分歧形式化 Diff：五黄入中“随原山阴阳” vs “一律顺飞” -/

/-- 五黄入中顺逆规则策略。 -/
inductive FiveCenterPolicy where
  | byOriginMountain -- 《沈氏玄空学》主流：五黄入中随原坐/向山本身阴阳定顺逆
  | alwaysForward    -- “五黄一律顺飞”派：五黄入中不问阴阳一律顺飞
  deriving DecidableEq, Repr

def enteringIsForwardWith (pol : FiveCenterPolicy) (entering : Star) (origin : Mountain24) : Bool :=
  match Mountain24.ofPalaceDragon entering origin.dragon with
  | some m => m.isYang
  | none   =>
      match pol with
      | .byOriginMountain => origin.isYang
      | .alwaysForward    => true

def buildChartWith (pol : FiveCenterPolicy) (yun : Star) (sitting : Mountain24) : XuanKong.Chart :=
  let facing := sitting.opposite
  let mC := XuanKong.yunStar yun sitting.palaceStar
  let wC := XuanKong.yunStar yun facing.palaceStar
  { yun      := yun
    sitting  := sitting
    mCenter  := mC
    mForward := enteringIsForwardWith pol mC sitting
    wCenter  := wC
    wForward := enteringIsForwardWith pol wC facing }

/-- 默认策略与 `XuanKong.buildChart` 完全一致。 -/
theorem buildChartWith_default_eq (k : Star) (m : Mountain24) :
    buildChartWith .byOriginMountain k m = XuanKong.buildChart k m := rfl

/-- 全部 216 局中，两种流派排盘结果出现差异的 `(元运, 坐山)` 列表。 -/
def policyDiffCharts : List (Star × Mountain24) :=
  (XuanKong.finList 9).flatMap fun k =>
    (XuanKong.allMountains.filter fun m =>
      buildChartWith .byOriginMountain k m != buildChartWith .alwaysForward k m).map fun m => (k, m)

/-- **定理 6（流派分歧精确审计定理）**：
在全部 216 局中，“沈氏随原山阴阳派”与“五黄一律顺飞派”：
- 有 **192 局完全一致**（88.9%）；
- 精确在 **24 局产生分歧**（11.1%），且**每一处分歧都导致四大格局发生彻底翻转**
  （例如在九运下，`子山午向`、`癸山丁向`、`午山子向`、`丁山癸向` 会从双星会坐/会向直接翻转为“上山下水”！）。 -/
theorem policy_diff_exact :
    policyDiffCharts.length = 24 ∧
    (∀ p ∈ policyDiffCharts,
      (buildChartWith .byOriginMountain p.1 p.2).pattern ≠
      (buildChartWith .alwaysForward p.1 p.2).pattern) ∧
    (policyDiffCharts.filter fun p => p.1 == XuanKong.period9).map Prod.snd =
      [Mountain24.zi, Mountain24.gui, Mountain24.wu, Mountain24.ding] := by
  decide

end Audit

end FengShui
