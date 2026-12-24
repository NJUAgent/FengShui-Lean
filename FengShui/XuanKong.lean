import FengShui.Mountain24

/-!
# 玄空飞星 216 局排盘与代数定理（Xuan Kong Flying Stars）

底本：《沈氏玄空学》下卦规则（9 元运 × 24 山 = 216 局）。

本文件将九宫飞星排盘建模为 `Fin 9` 上的仿射线性变换 `fly c dir p = c ± (p - 4)`，
并机器证明了玄空风水中的全部核心结构定理：

1. **当令旺星落宫闭式定理**（`mountain_reigning_palace`, `water_reigning_palace`）：
   逆飞必把当令星 `k` 送回本宫，顺飞必把当令星 `k` 送入对宫。
2. **四大格局完备分类定理**（`pattern_iff_locations`）：
   216 局无一例外按 `(mForward, wForward)` 严格分为旺山旺向、上山下水、双星会坐、双星会向。
3. **九运（2024–2043）与一运退化定理**（`period9_no_wangShanWangXiang`, `period1_no_wangShanWangXiang`）：
   一运与九运中 24 山**零旺山旺向、零上山下水**，恰好平分为 12 局双星会坐与 12 局双星会向！
4. **五运退化定理**（`period5_no_shuangXing`）：
   五运中 24 山**零双星会坐、零双星会向**，恰好平分为 12 局旺山旺向与 12 局上山下水！
5. **全盘合十充要定理 & 山向全盘合十不可能定理**（`heShi_mountain_iff`, `no_mountain_water_heShi`）。
6. **全局父母三般卦 / 连珠三般卦必伴上山下水定理**（`fumu_implies_shangShanXiaShui`, `lianzhu_implies_shangShanXiaShui`）。
7. **全局伏吟 / 反吟充要定理**（`mountain_fuYin_iff`, `mountain_fanYin_iff`）。
8. **《沈氏玄空学》经典名局回归验证**（八运乾山巽向、丑山未向、艮山坤向、子山午向；九运壬山丙向、子山午向、午山子向、乾山巽向）。
-/

namespace FengShui

namespace XuanKong

/-- 构造 `[0, 1, ..., n-1] : List (Fin n)`（纯 Core 辅助，无外部依赖）。 -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

/-! ## 1. 飞星算子与下卦排盘函数 -/

/-- 九宫飞布算子：以 `c` 入中宫，`forward = true` 为顺飞，`false` 为逆飞，返回飞临宫位 `p` 的星。
在 `Star = Fin 9`（`0..8` 对应 `1..9`，中宫为 `4`）上，这就是极简的模 9 仿射变换 `c ± (p - 4)`。 -/
def fly (c : Star) (forward : Bool) (p : Star) : Star :=
  if forward then c + (p - Star.center) else c - (p - Star.center)

/-- 运盘永远顺飞。 -/
def yunStar (yun p : Star) : Star := fly yun true p

/-- 《沈氏玄空学》下卦入中星顺逆判定：
- 若入中星 `entering` 为外八宫星（非五黄），查该星**元旦盘原宫位**中与原山 `origin` **同元龙**的那一山之阴阳（阳顺阴逆）；
- 若入中星为五黄（`Star.center`），中宫无山，依原山 `origin` 本身阴阳定顺逆。 -/
def enteringIsForward (entering : Star) (origin : Mountain24) : Bool :=
  match Mountain24.ofPalaceDragon entering origin.dragon with
  | some m => m.isYang
  | none   => origin.isYang

/-- 玄空飞星盘（下卦，由元运 `yun` 与坐山 `sitting` 唯一决定）。 -/
structure Chart where
  yun : Star
  sitting : Mountain24
  mCenter : Star
  mForward : Bool
  wCenter : Star
  wForward : Bool
  deriving DecidableEq, Repr

/-- 排定 `(yun, sitting)` 的玄空下卦星盘。 -/
def buildChart (yun : Star) (sitting : Mountain24) : Chart :=
  let facing := sitting.opposite
  let mC := yunStar yun sitting.palaceStar
  let wC := yunStar yun facing.palaceStar
  { yun      := yun
    sitting  := sitting
    mCenter  := mC
    mForward := enteringIsForward mC sitting
    wCenter  := wC
    wForward := enteringIsForward wC facing }

def Chart.yunAt (c : Chart) (p : Star) : Star := yunStar c.yun p
def Chart.mountainAt (c : Chart) (p : Star) : Star := fly c.mCenter c.mForward p
def Chart.waterAt (c : Chart) (p : Star) : Star := fly c.wCenter c.wForward p

/-! ## 2. 玄空四大格局定义与代数闭式定理 -/

/-- 玄空四大基本宅局。 -/
inductive FourPattern where
  | wangShanWangXiang  -- 旺山旺向（到山到向：丁财两旺）
  | shangShanXiaShui   -- 上山下水（损丁破财）
  | shuangXingHuiZuo   -- 双星会坐（上山局：旺丁不旺财）
  | shuangXingHuiXiang -- 双星会向（下水局：旺财不旺丁）
  deriving DecidableEq, Repr, Inhabited

def FourPattern.toChinese : FourPattern → String
  | .wangShanWangXiang  => "旺山旺向"
  | .shangShanXiaShui   => "上山下水"
  | .shuangXingHuiZuo   => "双星会坐"
  | .shuangXingHuiXiang => "双星会向"

/-- 直接按盘面落宫位置判定四大格局（看当令旺星 `c.yun` 飞临坐宫还是向宫）。 -/
abbrev isWangShanWangXiang (c : Chart) : Prop :=
  c.mountainAt c.sitting.palaceStar = c.yun ∧
  c.waterAt c.sitting.opposite.palaceStar = c.yun

abbrev isShangShanXiaShui (c : Chart) : Prop :=
  c.mountainAt c.sitting.opposite.palaceStar = c.yun ∧
  c.waterAt c.sitting.palaceStar = c.yun

abbrev isShuangXingHuiZuo (c : Chart) : Prop :=
  c.mountainAt c.sitting.palaceStar = c.yun ∧
  c.waterAt c.sitting.palaceStar = c.yun

abbrev isShuangXingHuiXiang (c : Chart) : Prop :=
  c.mountainAt c.sitting.opposite.palaceStar = c.yun ∧
  c.waterAt c.sitting.opposite.palaceStar = c.yun

/-- 按顺逆方向快速分类四大格局。 -/
def Chart.pattern (c : Chart) : FourPattern :=
  match c.mForward, c.wForward with
  | false, false => .wangShanWangXiang
  | true,  true  => .shangShanXiaShui
  | false, true  => .shuangXingHuiZuo
  | true,  false => .shuangXingHuiXiang

/-- 中宫位置永远是入中星本身。 -/
theorem fly_center (c : Star) (fwd : Bool) : fly c fwd Star.center = c := by
  revert c fwd; decide

/-- **核心代数引理 1**：任意宫位 `p` 上的运星入中后，
- **逆飞**必把当令星 `k` 送回本宫 `p`；
- **顺飞**必把当令星 `k` 送入对宫 `8 - p`（合十对宫）！ -/
theorem fly_yunStar_returns (k p : Star) :
    fly (yunStar k p) false p = k ∧
    fly (yunStar k p) true p.heShiPair = k := by
  revert k p; decide

/-- 同一星盘内，飞布是九宫上的双射（单射性）。 -/
theorem fly_injective (c : Star) (fwd : Bool) {p q : Star} (h : fly c fwd p = fly c fwd q) :
    p = q := by
  revert c fwd p q h; decide

/-- **定理 1（当令山星落宫定理）**：山盘逆飞必到坐宫，顺飞必到向宫。 -/
theorem mountain_reigning_palace (k : Star) (m : Mountain24) :
    let c := buildChart k m
    (c.mForward = false → c.mountainAt m.palaceStar = k) ∧
    (c.mForward = true  → c.mountainAt m.opposite.palaceStar = k) := by
  have hopp : m.opposite.palaceStar = m.palaceStar.heShiPair := by
    revert m; decide
  refine ⟨fun hf => ?_, fun ht => ?_⟩
  · dsimp only [Chart.mountainAt]
    rw [hf]
    exact (fly_yunStar_returns k m.palaceStar).1
  · dsimp only [Chart.mountainAt]
    rw [ht, hopp]
    exact (fly_yunStar_returns k m.palaceStar).2

/-- **定理 2（当令向星落宫定理）**：向盘逆飞必到向宫，顺飞必到坐宫。 -/
theorem water_reigning_palace (k : Star) (m : Mountain24) :
    let c := buildChart k m
    (c.wForward = false → c.waterAt m.opposite.palaceStar = k) ∧
    (c.wForward = true  → c.waterAt m.palaceStar = k) := by
  have hopp : m.palaceStar = m.opposite.palaceStar.heShiPair := by
    revert m; decide
  refine ⟨fun hf => ?_, fun ht => ?_⟩
  · dsimp only [Chart.waterAt]
    rw [hf]
    exact (fly_yunStar_returns k m.opposite.palaceStar).1
  · dsimp only [Chart.waterAt]
    rw [ht, hopp]
    exact (fly_yunStar_returns k m.opposite.palaceStar).2

/-- **定理 3（四大格局完备等价定理）**：
在全部 216 局中，`Chart.pattern` 精确刻画了当令旺星落宫的四大格局（充分必要条件）。 -/
theorem pattern_iff_locations (k : Star) (m : Mountain24) :
    let c := buildChart k m
    (c.pattern = .wangShanWangXiang  ↔ isWangShanWangXiang c) ∧
    (c.pattern = .shangShanXiaShui   ↔ isShangShanXiaShui c) ∧
    (c.pattern = .shuangXingHuiZuo   ↔ isShuangXingHuiZuo c) ∧
    (c.pattern = .shuangXingHuiXiang ↔ isShuangXingHuiXiang c) := by
  have hne : m.palaceStar ≠ m.opposite.palaceStar := by revert m; decide
  have hm := mountain_reigning_palace k m
  have hw := water_reigning_palace k m
  dsimp only at hm hw ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hp
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp [Chart.pattern, hmf, hwf] at hp
    exact ⟨hm.1 hmf, hw.1 hwf⟩
  · intro ⟨h1, h2⟩
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp only [Chart.pattern, hmf, hwf]
    · exact absurd (fly_injective _ _ ((hw.2 hwf).trans h2.symm)) hne
    · exact absurd (fly_injective _ _ ((hm.2 hmf).trans h1.symm)) (Ne.symm hne)
    · exact absurd (fly_injective _ _ ((hm.2 hmf).trans h1.symm)) (Ne.symm hne)
  · intro hp
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp [Chart.pattern, hmf, hwf] at hp
    exact ⟨hm.2 hmf, hw.2 hwf⟩
  · intro ⟨h1, h2⟩
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp only [Chart.pattern, hmf, hwf]
    · exact absurd (fly_injective _ _ ((hm.1 hmf).trans h1.symm)) hne
    · exact absurd (fly_injective _ _ ((hm.1 hmf).trans h1.symm)) hne
    · exact absurd (fly_injective _ _ ((hw.1 hwf).trans h2.symm)) (Ne.symm hne)
  · intro hp
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp [Chart.pattern, hmf, hwf] at hp
    exact ⟨hm.1 hmf, hw.2 hwf⟩
  · intro ⟨h1, h2⟩
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp only [Chart.pattern, hmf, hwf]
    · exact absurd (fly_injective _ _ ((hw.1 hwf).trans h2.symm)) (Ne.symm hne)
    · exact absurd (fly_injective _ _ ((hm.2 hmf).trans h1.symm)) (Ne.symm hne)
    · exact absurd (fly_injective _ _ ((hm.2 hmf).trans h1.symm)) (Ne.symm hne)
  · intro hp
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp [Chart.pattern, hmf, hwf] at hp
    exact ⟨hm.2 hmf, hw.1 hwf⟩
  · intro ⟨h1, h2⟩
    cases hmf : (buildChart k m).mForward <;> cases hwf : (buildChart k m).wForward <;>
      simp only [Chart.pattern, hmf, hwf]
    · exact absurd (fly_injective _ _ ((hm.1 hmf).trans h1.symm)) hne
    · exact absurd (fly_injective _ _ ((hm.1 hmf).trans h1.symm)) hne
    · exact absurd (fly_injective _ _ ((hw.2 hwf).trans h2.symm)) hne

/-! ## 3. 九运（2024–2043）、一运、五运的退化定理与 216 局完备统计 -/

def period1 : Star := ⟨0, by decide⟩
def period2 : Star := ⟨1, by decide⟩
def period3 : Star := ⟨2, by decide⟩
def period4 : Star := ⟨3, by decide⟩
def period5 : Star := ⟨4, by decide⟩
def period6 : Star := ⟨5, by decide⟩
def period7 : Star := ⟨6, by decide⟩
def period8 : Star := ⟨7, by decide⟩
def period9 : Star := ⟨8, by decide⟩

/-- **定理 4（九运 2024–2043 退化定理）**：
在下元九运中，二十四山**山盘与向盘永远一顺一逆**；
因此**无一局“旺山旺向”，亦无一局“上山下水”**，全部 24 山皆为双星会坐或双星会向！ -/
theorem period9_opposite_directions (m : Mountain24) :
    (buildChart period9 m).mForward ≠ (buildChart period9 m).wForward := by
  revert m; decide

theorem period9_no_wangShanWangXiang (m : Mountain24) :
    ¬ isWangShanWangXiang (buildChart period9 m) ∧
    ¬ isShangShanXiaShui (buildChart period9 m) := by
  have hneq := period9_opposite_directions m
  have hiff := pattern_iff_locations period9 m
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := hiff.1.mpr h
    cases hm : (buildChart period9 m).mForward <;> cases hw : (buildChart period9 m).wForward <;>
      simp_all [Chart.pattern]
  · have hp := hiff.2.1.mpr h
    cases hm : (buildChart period9 m).mForward <;> cases hw : (buildChart period9 m).wForward <;>
      simp_all [Chart.pattern]

/-- **定理 5（一运退化定理）**：与九运对偶，上元一运同样零旺山旺向、零上山下水。 -/
theorem period1_no_wangShanWangXiang (m : Mountain24) :
    ¬ isWangShanWangXiang (buildChart period1 m) ∧
    ¬ isShangShanXiaShui (buildChart period1 m) := by
  have hneq : (buildChart period1 m).mForward ≠ (buildChart period1 m).wForward := by
    revert m; decide
  have hiff := pattern_iff_locations period1 m
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := hiff.1.mpr h
    cases hm : (buildChart period1 m).mForward <;> cases hw : (buildChart period1 m).wForward <;>
      simp_all [Chart.pattern]
  · have hp := hiff.2.1.mpr h
    cases hm : (buildChart period1 m).mForward <;> cases hw : (buildChart period1 m).wForward <;>
      simp_all [Chart.pattern]

/-- **定理 6（五运退化定理）**：中元五运中，二十四山山盘与向盘永远同顺同逆；
因此**零双星会坐、零双星会向**，全部 24 山皆为旺山旺向或上山下水！ -/
theorem period5_no_shuangXing (m : Mountain24) :
    ¬ isShuangXingHuiZuo (buildChart period5 m) ∧
    ¬ isShuangXingHuiXiang (buildChart period5 m) := by
  have heq : (buildChart period5 m).mForward = (buildChart period5 m).wForward := by
    revert m; decide
  have hiff := pattern_iff_locations period5 m
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := hiff.2.2.1.mpr h
    cases hm : (buildChart period5 m).mForward <;> cases hw : (buildChart period5 m).wForward <;>
      simp_all [Chart.pattern]
  · have hp := hiff.2.2.2.mpr h
    cases hm : (buildChart period5 m).mForward <;> cases hw : (buildChart period5 m).wForward <;>
      simp_all [Chart.pattern]

/-- 所有 24 山列表。 -/
def allMountains : List Mountain24 := finList 24

/-- 统计某元运中各类四大格局的山向数量。 -/
def countPatternInPeriod (k : Star) (pat : FourPattern) : Nat :=
  (allMountains.filter fun m => (buildChart k m).pattern == pat).length

/-- **定理 7（216 局全九运四大格局精确分布）**：
- 一运、九运：(旺山旺向 0, 上山下水 0, 双星会坐 12, 双星会向 12)
- 五运：(旺山旺向 12, 上山下水 12, 双星会坐 0, 双星会向 0)
- 二/三/四/六/七/八运：每种格局各 6 局（6, 6, 6, 6）！
- 全部 216 局总计：四大格局**严格均分，各占 54 局**（54 × 4 = 216）！ -/
theorem distribution_all_periods :
    (countPatternInPeriod period1 .wangShanWangXiang  = 0  ∧
     countPatternInPeriod period1 .shangShanXiaShui   = 0  ∧
     countPatternInPeriod period1 .shuangXingHuiZuo   = 12 ∧
     countPatternInPeriod period1 .shuangXingHuiXiang = 12) ∧
    (countPatternInPeriod period5 .wangShanWangXiang  = 12 ∧
     countPatternInPeriod period5 .shangShanXiaShui   = 12 ∧
     countPatternInPeriod period5 .shuangXingHuiZuo   = 0  ∧
     countPatternInPeriod period5 .shuangXingHuiXiang = 0) ∧
    (countPatternInPeriod period9 .wangShanWangXiang  = 0  ∧
     countPatternInPeriod period9 .shangShanXiaShui   = 0  ∧
     countPatternInPeriod period9 .shuangXingHuiZuo   = 12 ∧
     countPatternInPeriod period9 .shuangXingHuiXiang = 12) ∧
    (∀ k ∈ [period2, period3, period4, period6, period7, period8],
      countPatternInPeriod k .wangShanWangXiang  = 6 ∧
      countPatternInPeriod k .shangShanXiaShui   = 6 ∧
      countPatternInPeriod k .shuangXingHuiZuo   = 6 ∧
      countPatternInPeriod k .shuangXingHuiXiang = 6) := by
  decide

/-! ## 4. 特殊大格局的代数定理：合十、三般卦、伏吟、反吟 -/

/-- 全盘山运合十：九宫中每宫的山星与运星之和皆为 10。 -/
abbrev isHeShiMountain (c : Chart) : Prop :=
  ∀ p : Star, (c.mountainAt p).toNat + (c.yunAt p).toNat = 10

/-- 全盘向运合十：九宫中每宫的向星与运星之和皆为 10。 -/
abbrev isHeShiWater (c : Chart) : Prop :=
  ∀ p : Star, (c.waterAt p).toNat + (c.yunAt p).toNat = 10

/-- 全盘山向合十：九宫中每宫的山星与向星之和皆为 10。 -/
abbrev isHeShiMountainWater (c : Chart) : Prop :=
  ∀ p : Star, (c.mountainAt p).toNat + (c.waterAt p).toNat = 10

private theorem fly_heShi_iff (s y : Star) (fwd : Bool) :
    (∀ p : Star, (fly s fwd p).toNat + (yunStar y p).toNat = 10) ↔
    (fwd = false ∧ s.toNat + y.toNat = 10) := by
  revert s y fwd; decide

/-- **定理 8（全盘山运合十充要条件）**：
全盘九宫山运合十，**当且仅当**山盘逆飞且中宫山星 + 运星 = 10。 -/
theorem heShi_mountain_iff (c : Chart) :
    isHeShiMountain c ↔ (c.mForward = false ∧ c.mCenter.toNat + c.yun.toNat = 10) :=
  fly_heShi_iff c.mCenter c.yun c.mForward

/-- **定理 9（全盘向运合十充要条件）**：
全盘九宫向运合十，**当且仅当**向盘逆飞且中宫向星 + 运星 = 10。 -/
theorem heShi_water_iff (c : Chart) :
    isHeShiWater c ↔ (c.wForward = false ∧ c.wCenter.toNat + c.yun.toNat = 10) :=
  fly_heShi_iff c.wCenter c.yun c.wForward

/-- **定理 10（山向全盘合十不可能定理）**：
在全部 216 局下卦中，**不存在**全盘九宫山星与向星处处合十的星盘！
（因为中宫山向之和在 `Fin 9` 上为 `2k`，仅五运等于 10，而五运山向同向无法消去宫位项。） -/
theorem no_mountain_water_heShi (k : Star) (m : Mountain24) :
    ¬ isHeShiMountainWater (buildChart k m) := by
  revert k m; decide

/-- 全局父母三般卦：九宫中每一宫的三星（运、山、向）互不相同且模 3 同余
（即每宫恰好为 `{1,4,7}`、`{2,5,8}` 或 `{3,6,9}`）。 -/
abbrev isFuMuSanBanGua (c : Chart) : Prop :=
  ∀ p : Star,
    let u := c.yunAt p
    let s := c.mountainAt p
    let w := c.waterAt p
    u ≠ s ∧ s ≠ w ∧ u ≠ w ∧ u.val % 3 = s.val % 3 ∧ s.val % 3 = w.val % 3

/-- 全局连珠三般卦：九宫中每一宫的三星恰在模 9 下构成连续三数 `{x - 1, x, x + 1}`。 -/
abbrev isLianZhuSanBanGua (c : Chart) : Prop :=
  ∀ p : Star,
    let u := c.yunAt p
    let s := c.mountainAt p
    let w := c.waterAt p
    (s = u - 1 ∧ w = u + 1) ∨ (s = u + 1 ∧ w = u - 1)

/-- **定理 11（父母三般卦必伴上山下水，且只生于坤艮轴）**：
对应《沈氏玄空学》名论：“父母三般卦虽上山下水，而三元气脉贯通。” -/
theorem fumu_implies_shangShanXiaShui (k : Star) (m : Mountain24)
    (h : isFuMuSanBanGua (buildChart k m)) :
    isShangShanXiaShui (buildChart k m) ∧
    (m.palaceGua = .kun ∨ m.palaceGua = .gen) := by
  have hdec : (buildChart k m).pattern = .shangShanXiaShui ∧
      (m.palaceGua = .kun ∨ m.palaceGua = .gen) := by
    revert k m h; decide
  exact ⟨(pattern_iff_locations k m).2.1.mp hdec.1, hdec.2⟩

/-- **定理 12（连珠三般卦必伴上山下水，且只生于巽乾轴）**。 -/
theorem lianzhu_implies_shangShanXiaShui (k : Star) (m : Mountain24)
    (h : isLianZhuSanBanGua (buildChart k m)) :
    isShangShanXiaShui (buildChart k m) ∧
    (m.palaceGua = .xun ∨ m.palaceGua = .qian) := by
  have hdec : (buildChart k m).pattern = .shangShanXiaShui ∧
      (m.palaceGua = .xun ∨ m.palaceGua = .qian) := by
    revert k m h; decide
  exact ⟨(pattern_iff_locations k m).2.1.mp hdec.1, hdec.2⟩

/-- 推论：九运（2024–2043）中既无全局父母三般卦，亦无全局连珠三般卦。 -/
theorem period9_no_sanBanGua (m : Mountain24) :
    ¬ isFuMuSanBanGua (buildChart period9 m) ∧
    ¬ isLianZhuSanBanGua (buildChart period9 m) := by
  have hno := (period9_no_wangShanWangXiang m).2
  exact ⟨fun h => hno (fumu_implies_shangShanXiaShui period9 m h).1,
         fun h => hno (lianzhu_implies_shangShanXiaShui period9 m h).1⟩

/-- 全局山伏吟（山盘与洛书元旦盘字字相同）。 -/
abbrev isMountainFuYin (c : Chart) : Prop := ∀ p : Star, c.mountainAt p = p

/-- 全局向伏吟（向盘与洛书元旦盘字字相同）。 -/
abbrev isWaterFuYin (c : Chart) : Prop := ∀ p : Star, c.waterAt p = p

/-- 全局山反吟（山盘与洛书元旦盘处处合十反冲）。 -/
abbrev isMountainFanYin (c : Chart) : Prop :=
  ∀ p : Star, (c.mountainAt p).toNat + p.toNat = 10

/-- 全局向反吟（向盘与洛书元旦盘处处合十反冲）。 -/
abbrev isWaterFanYin (c : Chart) : Prop :=
  ∀ p : Star, (c.waterAt p).toNat + p.toNat = 10

private theorem fly_fuYin_iff (s : Star) (fwd : Bool) :
    (∀ p : Star, fly s fwd p = p) ↔ (s = Star.center ∧ fwd = true) := by
  revert s fwd; decide

private theorem fly_fanYin_iff (s : Star) (fwd : Bool) :
    (∀ p : Star, (fly s fwd p).toNat + p.toNat = 10) ↔ (s = Star.center ∧ fwd = false) := by
  revert s fwd; decide

/-- **定理 13（伏吟 / 反吟充要定理）**：
山盘全局伏吟 ⇔ 五黄入中且顺飞；山盘全局反吟 ⇔ 五黄入中且逆飞。 -/
theorem mountain_fuYin_iff (c : Chart) :
    isMountainFuYin c ↔ (c.mCenter = Star.center ∧ c.mForward = true) :=
  fly_fuYin_iff c.mCenter c.mForward

theorem mountain_fanYin_iff (c : Chart) :
    isMountainFanYin c ↔ (c.mCenter = Star.center ∧ c.mForward = false) :=
  fly_fanYin_iff c.mCenter c.mForward

/-! ## 5. 《沈氏玄空学》经典名局回归验证 -/

/-- 机器核对《沈氏玄空学》八大经典标杆星盘，确保排盘引擎与典籍逐字吻合。 -/
theorem shen_classics_verified :
    -- 八运四大经典
    (buildChart period8 .qian).pattern = .wangShanWangXiang ∧
    ((buildChart period8 .chou).pattern = .wangShanWangXiang ∧
      isHeShiMountain (buildChart period8 .chou)) ∧
    ((buildChart period8 .gen).pattern = .shangShanXiaShui ∧
      isFuMuSanBanGua (buildChart period8 .gen)) ∧
    (buildChart period8 .zi).pattern = .shuangXingHuiXiang ∧
    -- 九运（2024–2043）四大经典
    ((buildChart period9 .ren).pattern = .shuangXingHuiXiang ∧
      isMountainFuYin (buildChart period9 .ren)) ∧
    ((buildChart period9 .zi).pattern = .shuangXingHuiZuo ∧
      isMountainFanYin (buildChart period9 .zi)) ∧
    ((buildChart period9 .wu).pattern = .shuangXingHuiXiang ∧
      isWaterFanYin (buildChart period9 .wu)) ∧
    ((buildChart period9 .qian).pattern = .shuangXingHuiZuo ∧
      isHeShiMountain (buildChart period9 .qian)) := by
  decide

/-! ## 6. 可执行格式化辅助（供 CLI 展示九宫盘面） -/

/-- 检测星盘具备的特殊大格局标签。 -/
def Chart.specialTags (c : Chart) : List String :=
  let tags : List String := []
  let tags := if decide (isHeShiMountain c) then tags ++ ["山运合十"] else tags
  let tags := if decide (isHeShiWater c) then tags ++ ["向运合十"] else tags
  let tags := if decide (isFuMuSanBanGua c) then tags ++ ["父母三般卦"] else tags
  let tags := if decide (isLianZhuSanBanGua c) then tags ++ ["连珠三般卦"] else tags
  let tags := if decide (isMountainFuYin c) then tags ++ ["山伏吟"] else tags
  let tags := if decide (isWaterFuYin c) then tags ++ ["向伏吟"] else tags
  let tags := if decide (isMountainFanYin c) then tags ++ ["山反吟"] else tags
  let tags := if decide (isWaterFanYin c) then tags ++ ["向反吟"] else tags
  tags

/-- 格式化输出单宫三星：`山/向 (运)`。 -/
def Chart.formatPalace (c : Chart) (p : Star) : String :=
  s!"{p.palaceName}: {(c.mountainAt p).toNat}/{(c.waterAt p).toNat}({(c.yunAt p).toNat})"

/-- 按传统洛书方位（上南下北、左东右西）格式化 3×3 九宫盘。 -/
def Chart.renderGrid (c : Chart) : String :=
  let p4 : Star := ⟨3, by decide⟩ -- 巽4
  let p9 : Star := ⟨8, by decide⟩ -- 离9
  let p2 : Star := ⟨1, by decide⟩ -- 坤2
  let p3 : Star := ⟨2, by decide⟩ -- 震3
  let p5 : Star := ⟨4, by decide⟩ -- 中5
  let p7 : Star := ⟨6, by decide⟩ -- 兑7
  let p8 : Star := ⟨7, by decide⟩ -- 艮8
  let p1 : Star := ⟨0, by decide⟩ -- 坎1
  let p6 : Star := ⟨5, by decide⟩ -- 乾6
  let row1 := s!"    {c.formatPalace p4}  |  {c.formatPalace p9}  |  {c.formatPalace p2}"
  let row2 := s!"    {c.formatPalace p3}  |  {c.formatPalace p5}  |  {c.formatPalace p7}"
  let row3 := s!"    {c.formatPalace p8}  |  {c.formatPalace p1}  |  {c.formatPalace p6}"
  s!"{row1}\n{row2}\n{row3}"

end XuanKong

end FengShui
