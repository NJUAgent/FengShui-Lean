/-!
# 八卦、大游年歌与八宅派的群论结构（BaZhai & ℤ₂³）

将八卦编码为 3-bit 向量空间 `BitVec 3`（上爻、中爻、初爻，`1` 为阳爻、`0` 为阴爻），
将传统《八宅明镜》的八首《大游年歌》逐字写成查表函数，然后证明：

1. **口诀 = 异或（`dayounian_eq_xor`）**：全部 64 条《大游年歌》查表结果，
   与简洁的 3-bit 按位异或公式 `starOfMask (mansion ^^^ dir)` 逐点 100% 等价；
2. **对称性（`bazhai_symmetric`）**：A 宅看 B 方的星永远等于 B 宅看 A 方的星；
3. **双射性（`bazhai_bijective`）**：对任意宅卦，八方到八星构成严格双射；
4. **子群与陪集定理（`auspicious_masks_subgroup`、`east_west_matching`）**：
   四吉星（伏位、生气、延年、天医）的异或掩码 `{000, 100, 111, 011}` 恰好构成 `ℤ₂³` 中
   唯一由 `中爻 = 初爻` 定义的 4 阶子群 `H`；
   **西四宅（乾坤艮兑）与东四宅（坎离震巽）正是商群 `ℤ₂³ / H ≅ ℤ₂` 的两个陪集**！
   因此“东四命配东四宅、西四命配西四宅”是一个严格的群论推论。
-/

namespace FengShui

/-- 八卦。 -/
inductive Gua where
  | qian -- 乾 ☰ 111（西北）
  | dui  -- 兑 ☱ 011（正西）
  | li   -- 离 ☲ 101（正南）
  | zhen -- 震 ☳ 001（正东）
  | xun  -- 巽 ☴ 110（东南）
  | kan  -- 坎 ☵ 010（正北）
  | gen  -- 艮 ☶ 100（东北）
  | kun  -- 坤 ☷ 000（西南）
  deriving DecidableEq, Repr, Inhabited

namespace Gua

/-- 三爻编码：bit2 = 上爻，bit1 = 中爻，bit0 = 初爻（`1` 阳，`0` 阴）。 -/
def toBits : Gua → BitVec 3
  | .qian => 0b111#3
  | .dui  => 0b011#3
  | .li   => 0b101#3
  | .zhen => 0b001#3
  | .xun  => 0b110#3
  | .kan  => 0b010#3
  | .gen  => 0b100#3
  | .kun  => 0b000#3

def ofBits : BitVec 3 → Gua
  | 0b111#3 => .qian
  | 0b011#3 => .dui
  | 0b101#3 => .li
  | 0b001#3 => .zhen
  | 0b110#3 => .xun
  | 0b010#3 => .kan
  | 0b100#3 => .gen
  | 0b000#3 => .kun

def toChinese : Gua → String
  | .qian => "乾"
  | .dui  => "兑"
  | .li   => "离"
  | .zhen => "震"
  | .xun  => "巽"
  | .kan  => "坎"
  | .gen  => "艮"
  | .kun  => "坤"

def directionName : Gua → String
  | .kan  => "北(坎)"
  | .gen  => "东北(艮)"
  | .zhen => "东(震)"
  | .xun  => "东南(巽)"
  | .li   => "南(离)"
  | .kun  => "西南(坤)"
  | .dui  => "西(兑)"
  | .qian => "西北(乾)"

/-- 后天八卦顺时针方位序（自坎北起：坎、艮、震、巽、离、坤、兑、乾）。 -/
def laterHeavenOrder : List Gua := [.kan, .gen, .zhen, .xun, .li, .kun, .dui, .qian]

/-- 洛书宫数。 -/
def luoShuNum : Gua → Nat
  | .kan  => 1
  | .kun  => 2
  | .zhen => 3
  | .xun  => 4
  | .qian => 6
  | .dui  => 7
  | .gen  => 8
  | .li   => 9

/-- 东四宅（坎、离、震、巽）vs 西四宅（乾、坤、艮、兑）。 -/
def isEastGroup : Gua → Bool
  | .kan | .li | .zhen | .xun => true
  | .qian | .kun | .gen | .dui => false

theorem ofBits_toBits (g : Gua) : ofBits (toBits g) = g := by
  cases g <;> rfl

theorem toBits_ofBits (v : BitVec 3) : toBits (ofBits v) = v := by
  revert v; decide

end Gua

/-- 八宅游年八星。 -/
inductive BaZhaiStar where
  | fuWei   -- 伏位（吉）
  | shengQi -- 生气（大吉）
  | yanNian -- 延年（吉）
  | tianYi  -- 天医（吉）
  | huoHai  -- 祸害（凶）
  | liuSha  -- 六煞（凶）
  | wuGui   -- 五鬼（凶）
  | jueMing -- 绝命（大凶）
  deriving DecidableEq, Repr, Inhabited

namespace BaZhaiStar

def isAuspicious : BaZhaiStar → Bool
  | .fuWei | .shengQi | .yanNian | .tianYi => true
  | .huoHai | .liuSha | .wuGui | .jueMing  => false

def toChinese : BaZhaiStar → String
  | .fuWei   => "伏位"
  | .shengQi => "生气"
  | .yanNian => "延年"
  | .tianYi  => "天医"
  | .huoHai  => "祸害"
  | .liuSha  => "六煞"
  | .wuGui   => "五鬼"
  | .jueMing => "绝命"

def toShort : BaZhaiStar → String
  | .fuWei   => "伏"
  | .shengQi => "生"
  | .yanNian => "延"
  | .tianYi  => "天"
  | .huoHai  => "祸"
  | .liuSha  => "六"
  | .wuGui   => "五"
  | .jueMing => "绝"

end BaZhaiStar

/-! ## 1. 传统《大游年歌》逐字查表（底本：《八宅明镜》）

- 乾六天五祸绝延生（乾为伏位，顺时针自坎起：坎六、艮天、震五、巽祸、离绝、坤延、兑生）
- 坎五天生延绝祸六（坎为伏位，顺时针自艮起：艮五、震天、巽生、离延、坤绝、兑祸、乾六）
- 艮六绝祸生延天五（艮为伏位，顺时针自震起：震六、巽绝、离祸、坤生、兑延、乾天、坎五）
- 震延生祸绝五天六（震为伏位，顺时针自巽起：巽延、离生、坤祸、兑绝、乾五、坎天、艮六）
- 巽天五六祸生绝延（巽为伏位，顺时针自离起：离天、坤五、兑六、乾祸、坎生、艮绝、震延）
- 离六五绝延祸生天（离为伏位，顺时针自坤起：坤六、兑五、乾绝、坎延、艮祸、震生、巽天）
- 坤天延绝生祸五六（坤为伏位，顺时针自兑起：兑天、乾延、坎绝、艮生、震祸、巽五、离六）
- 兑生祸延绝六五天（兑为伏位，顺时针自乾起：乾生、坎祸、艮延、震绝、巽六、离五、坤天）
-/

def daYouNianTable (mansion dir : Gua) : BaZhaiStar :=
  match mansion, dir with
  -- 乾六天五祸绝延生
  | .qian, .qian => .fuWei
  | .qian, .kan  => .liuSha
  | .qian, .gen  => .tianYi
  | .qian, .zhen => .wuGui
  | .qian, .xun  => .huoHai
  | .qian, .li   => .jueMing
  | .qian, .kun  => .yanNian
  | .qian, .dui  => .shengQi
  -- 坎五天生延绝祸六
  | .kan,  .kan  => .fuWei
  | .kan,  .gen  => .wuGui
  | .kan,  .zhen => .tianYi
  | .kan,  .xun  => .shengQi
  | .kan,  .li   => .yanNian
  | .kan,  .kun  => .jueMing
  | .kan,  .dui  => .huoHai
  | .kan,  .qian => .liuSha
  -- 艮六绝祸生延天五
  | .gen,  .gen  => .fuWei
  | .gen,  .zhen => .liuSha
  | .gen,  .xun  => .jueMing
  | .gen,  .li   => .huoHai
  | .gen,  .kun  => .shengQi
  | .gen,  .dui  => .yanNian
  | .gen,  .qian => .tianYi
  | .gen,  .kan  => .wuGui
  -- 震延生祸绝五天六
  | .zhen, .zhen => .fuWei
  | .zhen, .xun  => .yanNian
  | .zhen, .li   => .shengQi
  | .zhen, .kun  => .huoHai
  | .zhen, .dui  => .jueMing
  | .zhen, .qian => .wuGui
  | .zhen, .kan  => .tianYi
  | .zhen, .gen  => .liuSha
  -- 巽天五六祸生绝延
  | .xun,  .xun  => .fuWei
  | .xun,  .li   => .tianYi
  | .xun,  .kun  => .wuGui
  | .xun,  .dui  => .liuSha
  | .xun,  .qian => .huoHai
  | .xun,  .kan  => .shengQi
  | .xun,  .gen  => .jueMing
  | .xun,  .zhen => .yanNian
  -- 离六五绝延祸生天
  | .li,   .li   => .fuWei
  | .li,   .kun  => .liuSha
  | .li,   .dui  => .wuGui
  | .li,   .qian => .jueMing
  | .li,   .kan  => .yanNian
  | .li,   .gen  => .huoHai
  | .li,   .zhen => .shengQi
  | .li,   .xun  => .tianYi
  -- 坤天延绝生祸五六
  | .kun,  .kun  => .fuWei
  | .kun,  .dui  => .tianYi
  | .kun,  .qian => .yanNian
  | .kun,  .kan  => .jueMing
  | .kun,  .gen  => .shengQi
  | .kun,  .zhen => .huoHai
  | .kun,  .xun  => .wuGui
  | .kun,  .li   => .liuSha
  -- 兑生祸延绝六五天
  | .dui,  .dui  => .fuWei
  | .dui,  .qian => .shengQi
  | .dui,  .kan  => .huoHai
  | .dui,  .gen  => .yanNian
  | .dui,  .zhen => .jueMing
  | .dui,  .xun  => .liuSha
  | .dui,  .li   => .wuGui
  | .dui,  .kun  => .tianYi

/-! ## 2. 群论异或公式（ℤ₂³ 上的 XOR 作用） -/

/-- 由三爻变化掩码唯一决定八星：
- `000`（不变）→ 伏位
- `100`（变上爻）→ 生气
- `111`（三爻全变）→ 延年
- `011`（变中初爻）→ 天医
- `001`（变初爻）→ 祸害
- `101`（变上初爻）→ 六煞
- `110`（变上中爻）→ 五鬼
- `010`（变中爻）→ 绝命 -/
def starOfMask : BitVec 3 → BaZhaiStar
  | 0b000#3 => .fuWei
  | 0b100#3 => .shengQi
  | 0b111#3 => .yanNian
  | 0b011#3 => .tianYi
  | 0b001#3 => .huoHai
  | 0b101#3 => .liuSha
  | 0b110#3 => .wuGui
  | 0b010#3 => .jueMing

def maskOfStar : BaZhaiStar → BitVec 3
  | .fuWei   => 0b000#3
  | .shengQi => 0b100#3
  | .yanNian => 0b111#3
  | .tianYi  => 0b011#3
  | .huoHai  => 0b001#3
  | .liuSha  => 0b101#3
  | .wuGui   => 0b110#3
  | .jueMing => 0b010#3

/-- 纯代数异或公式。 -/
def xorStar (mansion dir : Gua) : BaZhaiStar :=
  starOfMask (mansion.toBits ^^^ dir.toBits)

/-- **定理 1（口诀即异或）**：64 条传统《大游年歌》查表与 3-bit XOR 公式逐点完全等价！ -/
theorem dayounian_eq_xor (m d : Gua) : daYouNianTable m d = xorStar m d := by
  cases m <;> cases d <;> rfl

/-- **定理 2（八宅对称性）**：A 宅看 B 方的星，永远等于 B 宅看 A 方的星（源于异或交换律）。 -/
theorem bazhai_symmetric (m d : Gua) : daYouNianTable m d = daYouNianTable d m := by
  rw [dayounian_eq_xor, dayounian_eq_xor, xorStar, xorStar, BitVec.xor_comm]

/-- **定理 3（八方—八星双射）**：对任意宅卦 `m`，八个方位恰好不重不漏地对应八颗游年星。 -/
theorem bazhai_bijective (m : Gua) :
    (∀ d₁ d₂, daYouNianTable m d₁ = daYouNianTable m d₂ → d₁ = d₂) ∧
    (∀ s : BaZhaiStar, ∃ d : Gua, daYouNianTable m d = s) := by
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ h
    cases m <;> cases d₁ <;> cases d₂ <;> first | rfl | cases h
  · intro s
    refine ⟨Gua.ofBits (m.toBits ^^^ maskOfStar s), ?_⟩
    cases m <;> cases s <;> rfl

/-! ## 3. 东四宅 / 西四宅的本质：商群 ℤ₂³ / H 的两个陪集 -/

/-- 线性同态 `φ : ℤ₂³ → ℤ₂`：`φ(上, 中, 初) = 中 ⊕ 初`。
- `φ(v) = false`（中爻 = 初爻）：构成 4 阶子群 `H`（恰好是西四宅：乾坤艮兑）；
- `φ(v) = true`（中爻 ≠ 初爻）：构成另一陪集 `H ⊕ 001`（恰好是东四宅：坎离震巽）。 -/
def cosetHom (v : BitVec 3) : Bool :=
  xor (v.getLsbD 1) (v.getLsbD 0)

/-- `cosetHom` 是群同态：`φ(u ⊕ v) = φ(u) ⊕ φ(v)`。 -/
theorem cosetHom_xor (u v : BitVec 3) :
    cosetHom (u ^^^ v) = xor (cosetHom u) (cosetHom v) := by
  revert u v; decide

/-- **定理 4（四吉星构成 4 阶子群 `ker φ`）**：
一个掩码对应四吉星（伏位、生气、延年、天医），当且仅当它落在子群 `H = ker cosetHom` 内。 -/
theorem auspicious_iff_in_kernel (v : BitVec 3) :
    (starOfMask v).isAuspicious = true ↔ cosetHom v = false := by
  revert v; decide

/-- 四吉星掩码构成 `ℤ₂³` 的子群：含幺元 `000` 且对 `^^^` 封闭。 -/
theorem auspicious_masks_subgroup :
    (starOfMask 0b000#3).isAuspicious = true ∧
    ∀ u v : BitVec 3,
      (starOfMask u).isAuspicious = true →
      (starOfMask v).isAuspicious = true →
      (starOfMask (u ^^^ v)).isAuspicious = true := by
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  rw [auspicious_iff_in_kernel] at hu hv ⊢
  rw [cosetHom_xor, hu, hv]
  rfl

/-- **定理 5（东四 / 西四就是陪集）**：某卦属于东四宅，当且仅当 `cosetHom g.toBits = true`。 -/
theorem eastGroup_iff_coset (g : Gua) : g.isEastGroup = cosetHom g.toBits := by
  cases g <;> rfl

/-- **定理 6（东四西四相配定理）**：
在任意宅卦 `m` 中，方位 `d` 落入四吉星（伏位、生气、延年、天医），
**当且仅当** `m` 与 `d` 属于同一陪集（同为东四，或同为西四）。 -/
theorem east_west_matching (m d : Gua) :
    (daYouNianTable m d).isAuspicious = true ↔ m.isEastGroup = d.isEastGroup := by
  rw [dayounian_eq_xor, xorStar, auspicious_iff_in_kernel, cosetHom_xor,
      eastGroup_iff_coset, eastGroup_iff_coset]
  cases cosetHom m.toBits <;> cases cosetHom d.toBits <;> decide

end FengShui
