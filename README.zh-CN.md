# FengShui-Lean · 中国风水学理气规则的 Lean 4 形式化审计

[![Verify Lean Proofs & Deploy Web](https://github.com/NJUAgent/FengShui-Lean/actions/workflows/ci.yml/badge.svg)](https://github.com/NJUAgent/FengShui-Lean/actions/workflows/ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.14.0-blue)
![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Zero External Deps](https://img.shields.io/badge/external%20deps-0-brightgreen)
![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)

**[English README](README.md)** · **[排版 PDF 论文报告](Formal-Audit-of-Chinese-Feng-Shui.pdf)** · **[在线交互网页版（GitHub Pages）](https://njuagent.github.io/FengShui-Lean/)**

> **纯 Lean 4（零 Mathlib 依赖、零 `sorry`、全标准公理）形式化验证库 + Lean 内核直出数据的零偏差交互网页版**。

---

## 一、普通用户能用这个项目做什么？

**它不能用来“算命”**（不算八字、不测姻缘官运、不承诺改运发财），它的四大实际用途是：

1. **买房 / 租房 / 装修时的零算错阳宅排盘助手**：输入出生年份与性别、建房/入伙年份、手机指南针在阳台测的朝向度数（`0°–359°`），一秒排出经过 Lean 4 验证的**玄空飞星 × 八宅叠加九宫盘**，并自动提示是否踩入兼向（±3° 替卦）交界线。
2. **九运（2024–2043）选朝向与开旁门决策工具**：带机器证明证书告诉你哪些完美组合数学上根本不存在（UNSAT），并直接列出西四命 6 座正向黄金坐向、东四命 5 组旁门破局方案。
3. **防忽悠的“流派打架照妖镜”**：一键切换《沈氏玄空学》“五黄随原山阴阳”与“五黄一律顺飞”两派，亲眼对比同一套房子如何格局翻转；同时拆穿“180 年大满贯神房”话术（机器证明为 **0 / 216 局**）。
4. **硬核数学与传统文化互动实验室**：亲手旋转洛书验证 $D_4$ 唯一性、做八卦三爻二进制异或（XOR）验证 64 条《大游年歌》口诀与群论陪集划分。

---

## 二、核心机器验证定理总表（全部零 `sorry`）

完整 46 条定理均可通过 `lake env lean VerifyAxioms.lean` 一键核验公理依赖：

| 模块 | 核心定理 | Lean 4 机器证明结论 |
| :--- | :--- | :--- |
| [WuXingGanZhi.lean](FengShui/WuXingGanZhi.lean) | `WuXing.tongguan_unique`、`jiazi_bijective_same_polarity`、`liuChong_liuHe_comm` | 五行相克必有唯一通关；六十甲子与 `Fin 60` 显式双射；地支六冲与六合在 $D_{12}$ 上可交换 |
| [LuoShu.lean](FengShui/LuoShu.lean) | `center_eq_5`、`all_corners_even`、`luoshu_unique` | 纯代数证明五必居中、偶必居角，**洛书在正方形 8 种对称（$D_4$）下是唯一 3×3 正规幻方** |
| [BaZhai.lean](FengShui/BaZhai.lean) | `dayounian_eq_xor`、`auspicious_masks_subgroup`、`east_west_matching` | **64 条《大游年歌》= 3-bit XOR 异或公式**；四吉星构成 4 阶子群 $\ker(\text{中}\oplus\text{初})$，**东四/西四宅即商群两个陪集** |
| [Mountain24.lean](FengShui/Mountain24.lean) | `isYang_eq_formula`（无任何公理依赖） | 二十四山三元龙阴阳表 = `xor (洛书宫数为偶) (属于地元龙)` |
| [XuanKong.lean](FengShui/XuanKong.lean) | `pattern_iff_locations`、`period9_no_wangShanWangXiang`、`distribution_all_periods` | 一/九运零旺山旺向与上山下水（12会坐+12会向）；五运零双星会合；216 局四大格局严格各占 54 局 |
| [XuanKong.lean](FengShui/XuanKong.lean) | `heShi_mountain_iff`、`no_mountain_water_heShi`、`fumu_implies_shangShanXiaShui` | 全盘合十充要条件；下卦永无山向合十；父母/连珠三般卦必伴上山下水且九运皆为零 |
| [Audit.lean](FengShui/Audit.lean) | **`grandSlam_impossible_180_years`**、`wangHeShi_dilemma` | **180 年全 216 局大满贯为 0 局**；仅有 8 局旺山旺向+合十，必二选一付出“玄空全局反吟”或“八宅正向绝命”代价 |
| [Audit.lean](FengShui/Audit.lean) | **`period9_east_frontDoor_impossible`**、`period9_heShi_vs_frontDoor` | **九运东四命正向开门数学无解（UNSAT）**；九运全部 4 个合十局正向必犯八宅“祸害” |
| [Audit.lean](FengShui/Audit.lean) | `period9_west_golden_exact`、`period9_east_sideDoor_exists` | 九运西四命正向黄金解精确为艮坤轴 6 座；东四命旁门破局精确为震/巽宅 5 组 |
| [Audit.lean](FengShui/Audit.lean) | `mingNum_matches_folk`、`mingGua_west_majority`、`policy_diff_exact` | 统一 1900s/2000s 命卦口诀；每 9 年 55.6% 为西四命；两派五黄策略 192 局一致、24 局翻转格局（九运 4 局） |

---

## 三、本地构建、审计与启动网页版

```bash
# 1. 编译全套 Lean 4 证明（无需下载 Mathlib，几秒完成）
lake build

# 2. 一键审计全部 46 条定理的公理依赖（零 sorryAx、零非标准公理）
lake env lean VerifyAxioms.lean

# 3. 命令行查看完整审计报告或交互查询
lake env lean --run Main.lean
lake env lean --run Main.lean -- query 2000 male 9 巽
lake env lean --run Main.lean -- query 1995 male 9 丑

# 4. 导出 Lean 验证数据并启动交互网页版（访问 http://127.0.0.1:8420/）
lake env lean --run Main.lean -- export-web
python3 -m http.server 8420 --bind 127.0.0.1 --directory web
```

---

## 四、Scope & Adequacy（范围与贴切性声明）

- **我们证明了什么（Correctness）**：在《八宅明镜》与《沈氏玄空学》下卦的明确规则底本下，上述全部代数等价关系、216 局分类、不可能定理与流派差异均由 Lean 4 内核严格认证。
- **我们没有证明什么（Adequacy）**：定理证明器无法、也不会证明“按某盘面居住就会旺丁发财”。本项目消除的是人工排盘失误、口诀歧义与规则自相矛盾，不对任何现实经验或玄学因果背书。

## 开源协议

[MIT License](LICENSE)
