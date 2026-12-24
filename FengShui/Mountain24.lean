import FengShui.BaZhai

/-!
# 二十四山与三元龙阴阳（24 Mountains & Three Yuan Dragons）

底本：《沈氏玄空学》标准二十四山三元龙与阴阳规定。

顺时针自坎宫起，每卦三山依次为 **地元龙、天元龙、人元龙**：
- 坎宫(1)：壬(地,阳)、子(天,阴)、癸(人,阴)
- 艮宫(8)：丑(地,阴)、艮(天,阳)、寅(人,阳)
- 震宫(3)：甲(地,阳)、卯(天,阴)、乙(人,阴)
- 巽宫(4)：辰(地,阴)、巽(天,阳)、巳(人,阳)
- 离宫(9)：丙(地,阳)、午(天,阴)、丁(人,阴)
- 坤宫(2)：未(地,阴)、坤(天,阳)、申(人,阳)
- 兑宫(7)：庚(地,阳)、酉(天,阴)、辛(人,阴)
- 乾宫(6)：戌(地,阴)、乾(天,阳)、亥(人,阳)

核心代数发现（`isYang_eq_formula`）：
二十四山阴阳表完全等价于一句话公式：
`isYang(m) = xor (洛书宫数为偶) (属于地元龙)`。
-/

namespace FengShui

/-- 九星 / 九宫编号，用 `Fin 9`（`0..8` 对应洛书 `1..9`，中宫 `5` 为 `4`）。
在该编码下，“两星合十（`a + b = 10`）”恰好等价于 `Fin 9` 中的 `a + b = 8`！ -/
abbrev Star := Fin 9

namespace Star

def toNat (s : Star) : Nat := s.val + 1

def ofNat1 (n : Nat) (h1 : 1 ≤ n) (h9 : n ≤ 9) : Star :=
  ⟨n - 1, by omega⟩

/-- 中宫（五黄，数值 5，索引 4）。 -/
def center : Star := ⟨4, by decide⟩

/-- 洛书对宫 / 合十补星：`opposite s` 满足 `s.toNat + (opposite s).toNat = 10`。 -/
def heShiPair (s : Star) : Star := ⟨8 - s.val, by omega⟩

theorem heShiPair_sum_10 (s : Star) : s.toNat + s.heShiPair.toNat = 10 := by
  rcases s with ⟨v, hv⟩
  simp [toNat, heShiPair]
  omega

/-- 核心算术桥梁：在 `Fin 9` 上 `a + b = 8` 当且仅当原数值之和等于 10。 -/
theorem add_eq_eight_iff_sum_ten (a b : Star) :
    a + b = (⟨8, by decide⟩ : Star) ↔ a.toNat + b.toNat = 10 := by
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  simp only [toNat, Fin.ext_iff, Fin.val_add]
  omega

def guaOfOuterPalace : Star → Option Gua
  | ⟨0, _⟩ => some .kan   -- 1 坎
  | ⟨1, _⟩ => some .kun   -- 2 坤
  | ⟨2, _⟩ => some .zhen  -- 3 震
  | ⟨3, _⟩ => some .xun   -- 4 巽
  | ⟨4, _⟩ => none        -- 5 中宫
  | ⟨5, _⟩ => some .qian  -- 6 乾
  | ⟨6, _⟩ => some .dui   -- 7 兑
  | ⟨7, _⟩ => some .gen   -- 8 艮
  | ⟨8, _⟩ => some .li    -- 9 离

def palaceName : Star → String
  | ⟨0, _⟩ => "坎(1)"
  | ⟨1, _⟩ => "坤(2)"
  | ⟨2, _⟩ => "震(3)"
  | ⟨3, _⟩ => "巽(4)"
  | ⟨4, _⟩ => "中(5)"
  | ⟨5, _⟩ => "乾(6)"
  | ⟨6, _⟩ => "兑(7)"
  | ⟨7, _⟩ => "艮(8)"
  | ⟨8, _⟩ => "离(9)"

end Star

/-- 三元龙：地元龙、天元龙、人元龙。 -/
inductive YuanDragon where
  | earth  -- 地元龙（每宫第 1 山）
  | heaven -- 天元龙（每宫第 2 山，父母卦）
  | human  -- 人元龙（每宫第 3 山）
  deriving DecidableEq, Repr, Inhabited

def YuanDragon.toChinese : YuanDragon → String
  | .earth  => "地"
  | .heaven => "天"
  | .human  => "人"

/-- 二十四山（`Fin 24`，自坎宫壬山起顺时针编号 `0..23`）。 -/
abbrev Mountain24 := Fin 24

namespace Mountain24

def names : Array String :=
  #[ "壬", "子", "癸"   -- 0,1,2   坎(1)
   , "丑", "艮", "寅"   -- 3,4,5   艮(8)
   , "甲", "卯", "乙"   -- 6,7,8   震(3)
   , "辰", "巽", "巳"   -- 9,10,11 巽(4)
   , "丙", "午", "丁"   -- 12,13,14 离(9)
   , "未", "坤", "申"   -- 15,16,17 坤(2)
   , "庚", "酉", "辛"   -- 18,19,20 兑(7)
   , "戌", "乾", "亥" ] -- 21,22,23 乾(6)

def toChinese (m : Mountain24) : String := names[m.val]!

-- 常用山向命名常量
def ren  : Mountain24 := ⟨0,  by decide⟩
def zi   : Mountain24 := ⟨1,  by decide⟩
def gui  : Mountain24 := ⟨2,  by decide⟩
def chou : Mountain24 := ⟨3,  by decide⟩
def gen  : Mountain24 := ⟨4,  by decide⟩
def yin  : Mountain24 := ⟨5,  by decide⟩
def jia  : Mountain24 := ⟨6,  by decide⟩
def mao  : Mountain24 := ⟨7,  by decide⟩
def yi   : Mountain24 := ⟨8,  by decide⟩
def chen : Mountain24 := ⟨9,  by decide⟩
def xun  : Mountain24 := ⟨10, by decide⟩
def si   : Mountain24 := ⟨11, by decide⟩
def bing : Mountain24 := ⟨12, by decide⟩
def wu   : Mountain24 := ⟨13, by decide⟩
def ding : Mountain24 := ⟨14, by decide⟩
def wei  : Mountain24 := ⟨15, by decide⟩
def kun  : Mountain24 := ⟨16, by decide⟩
def shen : Mountain24 := ⟨17, by decide⟩
def geng : Mountain24 := ⟨18, by decide⟩
def you  : Mountain24 := ⟨19, by decide⟩
def xin  : Mountain24 := ⟨20, by decide⟩
def xu   : Mountain24 := ⟨21, by decide⟩
def qian : Mountain24 := ⟨22, by decide⟩
def hai  : Mountain24 := ⟨23, by decide⟩

/-- 所属后天八卦宫（顺时针 0=坎, 1=艮, 2=震, 3=巽, 4=离, 5=坤, 6=兑, 7=乾）。 -/
def palaceGua (m : Mountain24) : Gua :=
  match m.val / 3 with
  | 0 => .kan
  | 1 => .gen
  | 2 => .zhen
  | 3 => .xun
  | 4 => .li
  | 5 => .kun
  | 6 => .dui
  | _ => .qian

/-- 所属洛书宫位（`0..8` 对应 `1..9`，绝不取中宫 `4`）。 -/
def palaceStar (m : Mountain24) : Star :=
  match m.val / 3 with
  | 0 => ⟨0, by decide⟩ -- 坎 1
  | 1 => ⟨7, by decide⟩ -- 艮 8
  | 2 => ⟨2, by decide⟩ -- 震 3
  | 3 => ⟨3, by decide⟩ -- 巽 4
  | 4 => ⟨8, by decide⟩ -- 离 9
  | 5 => ⟨1, by decide⟩ -- 坤 2
  | 6 => ⟨6, by decide⟩ -- 兑 7
  | _ => ⟨5, by decide⟩ -- 乾 6

/-- 所属三元龙（每宫 0=地、1=天、2=人）。 -/
def dragon (m : Mountain24) : YuanDragon :=
  match m.val % 3 with
  | 0 => .earth
  | 1 => .heaven
  | _ => .human

/-- 对向（朝向）：旋转 180°（+12 mod 24）。例如子山对午向、乾山对巽向。 -/
def opposite (m : Mountain24) : Mountain24 :=
  ⟨(m.val + 12) % 24, Nat.mod_lt _ (by decide)⟩

/-- 由外八宫（非中宫）与三元龙唯一反查对应的山。 -/
def ofPalaceDragon (p : Star) (d : YuanDragon) : Option Mountain24 :=
  let offset : Fin 3 := match d with | .earth => 0 | .heaven => 1 | .human => 2
  match p.val with
  | 0 => some ⟨0  + offset.val, by omega⟩ -- 坎(1)
  | 7 => some ⟨3  + offset.val, by omega⟩ -- 艮(8)
  | 2 => some ⟨6  + offset.val, by omega⟩ -- 震(3)
  | 3 => some ⟨9  + offset.val, by omega⟩ -- 巽(4)
  | 8 => some ⟨12 + offset.val, by omega⟩ -- 离(9)
  | 1 => some ⟨15 + offset.val, by omega⟩ -- 坤(2)
  | 6 => some ⟨18 + offset.val, by omega⟩ -- 兑(7)
  | 5 => some ⟨21 + offset.val, by omega⟩ -- 乾(6)
  | _ => none                              -- 中宫(5) 无山

/-- 《沈氏玄空学》二十四山三元龙阴阳逐山查表（`true` = 阳，`false` = 阴）。 -/
def isYangTable (m : Mountain24) : Bool :=
  match m.val with
  | 0  => true  | 1  => false | 2  => false -- 坎：壬阳 子阴 癸阴
  | 3  => false | 4  => true  | 5  => true  -- 艮：丑阴 艮阳 寅阳
  | 6  => true  | 7  => false | 8  => false -- 震：甲阳 卯阴 乙阴
  | 9  => false | 10 => true  | 11 => true  -- 巽：辰阴 巽阳 巳阳
  | 12 => true  | 13 => false | 14 => false -- 离：丙阳 午阴 丁阴
  | 15 => false | 16 => true  | 17 => true  -- 坤：未阴 坤阳 申阳
  | 18 => true  | 19 => false | 20 => false -- 兑：庚阳 酉阴 辛阴
  | 21 => false | 22 => true  | 23 => true  -- 乾：戌阴 乾阳 亥阳
  | _  => false

/-- 简洁代数公式：`isYang = xor (洛书宫数为偶) (属于地元龙)`。
（注：洛书偶宫即四隅卦乾坤艮巽，洛书奇宫即四正卦坎离震兑。） -/
def isYangFormula (m : Mountain24) : Bool :=
  xor (m.palaceStar.toNat % 2 == 0) (m.dragon == .earth)

/-- 统一采用 `isYang` 作为标准阴阳函数。 -/
abbrev isYang := isYangTable

/-! ## 二十四山结构定理 -/

/-- **定理 1（二十四山阴阳即奇偶异或）**：传统 24 山三元龙阴阳查表与简洁公式逐点 100% 等价！ -/
theorem isYang_eq_formula (m : Mountain24) : m.isYangTable = m.isYangFormula := by
  revert m; decide

/-- 二十四山永不落中宫 5。 -/
theorem palaceStar_ne_center (m : Mountain24) : m.palaceStar ≠ Star.center := by
  revert m; decide

/-- 朝向是对合且无不动点。 -/
theorem opposite_involutive (m : Mountain24) :
    m.opposite.opposite = m ∧ m.opposite ≠ m := by
  revert m; decide

/-- **坐山与朝向洛书宫数合十**（`palaceStar m + palaceStar m.opposite = 8` in `Fin 9`）。 -/
theorem opposite_palace_heShi (m : Mountain24) :
    m.palaceStar + m.opposite.palaceStar = (⟨8, by decide⟩ : Star) := by
  revert m; decide

/-- 坐山与朝向恒属同一元龙（地对地、天对天、人对人）。 -/
theorem opposite_same_dragon (m : Mountain24) : m.opposite.dragon = m.dragon := by
  revert m; decide

/-- **坐山与朝向恒同阴同阳**（因对宫奇偶性相同且同属一元龙）。 -/
theorem opposite_same_polarity (m : Mountain24) : m.opposite.isYang = m.isYang := by
  revert m; decide

/-- `ofPalaceDragon` 与 `(palaceStar, dragon)` 互逆。 -/
theorem ofPalaceDragon_self (m : Mountain24) :
    ofPalaceDragon m.palaceStar m.dragon = some m := by
  revert m; decide

/-- 坐向名称，如 `"子山午向"`。 -/
def pairName (m : Mountain24) : String :=
  s!"{m.toChinese}山{m.opposite.toChinese}向"

end Mountain24

end FengShui
