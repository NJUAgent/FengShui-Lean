/-!
# 五行与天干地支（WuXing & GanZhi）

将五行生克形式化为 5 阶循环群 `Fin 5` 上的算术关系，
将十天干、十二地支与六十甲子形式化为模算术与正十二边形对称群 `D₁₂` 上的结构。
零外部依赖，全部证明由 Lean 4 内核直接检验。
-/

namespace FengShui

/-! ## 1. 五行（Five Elements） -/

/-- 五行：木、火、土、金、水。 -/
inductive WuXing where
  | wood  -- 木
  | fire  -- 火
  | earth -- 土
  | metal -- 金
  | water -- 水
  deriving DecidableEq, Repr, Inhabited

namespace WuXing

def toFin : WuXing → Fin 5
  | .wood  => 0
  | .fire  => 1
  | .earth => 2
  | .metal => 3
  | .water => 4

def ofFin : Fin 5 → WuXing
  | ⟨0, _⟩ => .wood
  | ⟨1, _⟩ => .fire
  | ⟨2, _⟩ => .earth
  | ⟨3, _⟩ => .metal
  | ⟨4, _⟩ => .water

def toChinese : WuXing → String
  | .wood  => "木"
  | .fire  => "火"
  | .earth => "土"
  | .metal => "金"
  | .water => "水"

theorem ofFin_toFin (x : WuXing) : ofFin (toFin x) = x := by
  cases x <;> rfl

theorem toFin_ofFin (n : Fin 5) : toFin (ofFin n) = n := by
  match n with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

/-- 相生下一步：木→火→土→金→水→木。 -/
def shengNext (x : WuXing) : WuXing := ofFin (x.toFin + 1)

/-- 相克下一步：木→土→水→火→金→木。 -/
def keNext (x : WuXing) : WuXing := ofFin (x.toFin + 2)

/-- `x` 生 `y`。 -/
def Sheng (x y : WuXing) : Prop := x.shengNext = y

/-- `x` 克 `y`。 -/
def Ke (x y : WuXing) : Prop := x.keNext = y

instance (x y : WuXing) : Decidable (Sheng x y) := inferInstanceAs (Decidable (x.shengNext = y))
instance (x y : WuXing) : Decidable (Ke x y) := inferInstanceAs (Decidable (x.keNext = y))

/-- **生生为克**：我生者所生，即我所克（如木生火、火生土，故木克土）。 -/
theorem sheng_twice_eq_ke (x : WuXing) : x.shengNext.shengNext = x.keNext := by
  cases x <;> rfl

/-- **五步复始（相生周期为 5）**。 -/
theorem sheng_cycle_5 (x : WuXing) :
    x.shengNext.shengNext.shengNext.shengNext.shengNext = x := by
  cases x <;> rfl

/-- **五步复始（相克周期为 5）**。 -/
theorem ke_cycle_5 (x : WuXing) :
    x.keNext.keNext.keNext.keNext.keNext = x := by
  cases x <;> rfl

/-- **五行关系完备划分**：任意两个不同五行之间，必有“生、被生、克、被克”四种关系之一。 -/
theorem complete_partition (x y : WuXing) (h : x ≠ y) :
    Sheng x y ∨ Sheng y x ∨ Ke x y ∨ Ke y x := by
  cases x <;> cases y <;> simp_all [Sheng, Ke, shengNext, keNext, toFin, ofFin]

/-- 四种关系两两互斥（无歧义）。 -/
theorem relations_disjoint (x y : WuXing) :
    ¬ (Sheng x y ∧ Sheng y x) ∧
    ¬ (Sheng x y ∧ Ke x y) ∧
    ¬ (Sheng x y ∧ Ke y x) ∧
    ¬ (Ke x y ∧ Ke y x) := by
  cases x <;> cases y <;> decide

/-- **通关定理（贪生忘克）**：若 `x` 克 `y`，则存在唯一的通关五行 `m`，使得 `x` 生 `m` 且 `m` 生 `y`。
（例如金克木，唯一通关为水：金生水、水生木。） -/
theorem tongguan_unique (x y : WuXing) (h : Ke x y) :
    ∃ m : WuXing, (Sheng x m ∧ Sheng m y) ∧ ∀ m', (Sheng x m' ∧ Sheng m' y) → m' = m := by
  refine ⟨x.shengNext, ⟨rfl, ?_⟩, ?_⟩
  · simpa [Sheng, Ke, sheng_twice_eq_ke] using h
  · intro m' ⟨hm', _⟩
    exact hm'.symm

end WuXing

/-! ## 2. 天干、地支与六十甲子（Stems, Branches & Sexagenary Cycle） -/

/-- 十天干（甲0 乙1 丙2 丁3 戊4 己5 庚6 辛7 壬8 癸9）。 -/
abbrev Stem := Fin 10

/-- 十二地支（子0 丑1 寅2 卯3 辰4 巳5 午6 未7 申8 酉9 戌10 亥11）。 -/
abbrev Branch := Fin 12

def stemNames : Array String := #["甲", "乙", "丙", "丁", "戊", "己", "庚", "辛", "壬", "癸"]
def branchNames : Array String := #["子", "丑", "寅", "卯", "辰", "巳", "午", "未", "申", "酉", "戌", "亥"]

def Stem.toChinese (s : Stem) : String := stemNames[s.val]!
def Branch.toChinese (b : Branch) : String := branchNames[b.val]!

/-- 阳干判定（偶索引：甲丙戊庚壬为阳）。 -/
def isYangStem (s : Stem) : Bool := s.val % 2 == 0

/-- 阳支判定（偶索引：子寅辰午申戌为阳）。 -/
def isYangBranch (b : Branch) : Bool := b.val % 2 == 0

/-- 六十甲子映射：`k : Fin 60 ↦ (k mod 10, k mod 12)`。 -/
def jiaziAt (k : Fin 60) : Stem × Branch :=
  (⟨k.val % 10, Nat.mod_lt _ (by decide)⟩, ⟨k.val % 12, Nat.mod_lt _ (by decide)⟩)

/-- **阴阳同配定理**：六十甲子中阳干永配阳支、阴干永配阴支，绝不出现“甲丑”“乙子”等组合。 -/
theorem jiazi_same_polarity (k : Fin 60) :
    isYangStem (jiaziAt k).1 = isYangBranch (jiaziAt k).2 := by
  have h : (k.val % 10) % 2 = (k.val % 12) % 2 := by omega
  simp [jiaziAt, isYangStem, isYangBranch, h]

/-- **六十甲子无重复（单射性）**。 -/
theorem jiazi_injective : ∀ k₁ k₂ : Fin 60, jiaziAt k₁ = jiaziAt k₂ → k₁ = k₂ := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  simp only [jiaziAt, Prod.mk.injEq, Fin.mk.injEq] at h
  ext
  dsimp
  omega

/-- **六十甲子完备性（双射）**：任何同阴阳的干支对 `(s, b)` 都在六十甲子中恰好出现一次。 -/
theorem jiazi_bijective_same_polarity (s : Stem) (b : Branch)
    (hpol : isYangStem s = isYangBranch b) :
    ∃ k : Fin 60, jiaziAt k = (s, b) ∧ ∀ k', jiaziAt k' = (s, b) → k' = k := by
  -- 显式中国剩余定理构造：k = (36 * s + 25 * b) mod 60
  -- 注意：36 ≡ 6 (mod 10), 25 ≡ 5 (mod 10) ⇒ 36s + 25b ≡ 6s + 5b = s + 5(s+b) ≡ s (mod 10)（因 s+b 为偶数！）
  --      36 ≡ 0 (mod 12), 25 ≡ 1 (mod 12) ⇒ 36s + 25b ≡ b (mod 12)
  rcases s with ⟨sv, hsv⟩
  rcases b with ⟨bv, hbv⟩
  have hpar : sv % 2 = bv % 2 := by
    have h1 : (sv % 2 == 0) = true ↔ sv % 2 = 0 := by simp
    have h2 : (bv % 2 == 0) = true ↔ bv % 2 = 0 := by simp
    have hiff : sv % 2 = 0 ↔ bv % 2 = 0 := by
      simp only [isYangStem, isYangBranch] at hpol
      rw [← h1, ← h2, hpol]
    omega
  let k : Fin 60 := ⟨(36 * sv + 25 * bv) % 60, Nat.mod_lt _ (by decide)⟩
  have hk : jiaziAt k = (⟨sv, hsv⟩, ⟨bv, hbv⟩) := by
    simp only [jiaziAt, k, Prod.mk.injEq, Fin.mk.injEq]
    omega
  exact ⟨k, hk, fun k' hk' => jiazi_injective k' k (hk'.trans hk.symm)⟩

/-! ## 3. 地支对称结构：六冲、六合、三合（D₁₂） -/

/-- 地支六冲：子午、丑未、寅申、卯酉、辰戌、巳亥（对径点旋转 180°）。 -/
def liuChong (b : Branch) : Branch := ⟨(b.val + 6) % 12, Nat.mod_lt _ (by decide)⟩

/-- 地支六合：子丑、寅亥、卯戌、辰酉、巳申、午未（正十二边形轴反射）。 -/
def liuHe (b : Branch) : Branch := ⟨(13 - b.val) % 12, Nat.mod_lt _ (by decide)⟩

/-- 地支三合顺行下一步（旋转 120°，构成申子辰/亥卯未/寅午戌/巳酉丑四个正三角形）。 -/
def sanHeNext (b : Branch) : Branch := ⟨(b.val + 4) % 12, Nat.mod_lt _ (by decide)⟩

/-- 六冲是对合且无不动点。 -/
theorem liuChong_involutive (b : Branch) : liuChong (liuChong b) = b ∧ liuChong b ≠ b := by
  rcases b with ⟨v, hv⟩
  refine ⟨?_, ?_⟩
  · ext; simp [liuChong]; omega
  · intro h; simp [liuChong, Fin.ext_iff] at h; omega

/-- 六合是对合且无不动点。 -/
theorem liuHe_involutive (b : Branch) : liuHe (liuHe b) = b ∧ liuHe b ≠ b := by
  rcases b with ⟨v, hv⟩
  refine ⟨?_, ?_⟩
  · ext; simp [liuHe]; omega
  · intro h; simp [liuHe, Fin.ext_iff] at h; omega

/-- **冲合可交换定理**：在二面体群 `D₁₂` 中，中心反演（六冲）与轴反射（六合）可交换。 -/
theorem liuChong_liuHe_comm (b : Branch) : liuChong (liuHe b) = liuHe (liuChong b) := by
  rcases b with ⟨v, hv⟩
  ext; simp [liuChong, liuHe]; omega

/-- 三合局周期为 3。 -/
theorem sanHe_cycle_3 (b : Branch) : sanHeNext (sanHeNext (sanHeNext b)) = b := by
  rcases b with ⟨v, hv⟩
  ext; simp [sanHeNext]; omega

end FengShui
