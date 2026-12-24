# FengShui-Lean

[![Verify Lean Proofs & Deploy Web](https://github.com/NJUAgent/FengShui-Lean/actions/workflows/ci.yml/badge.svg)](https://github.com/NJUAgent/FengShui-Lean/actions/workflows/ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.14.0-blue)
![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![Dependencies](https://img.shields.io/badge/external%20deps-0-brightgreen)
![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)

**[中文版文档 (README.zh-CN.md)](README.zh-CN.md)** · **[Typeset Paper (PDF)](Formal-Audit-of-Chinese-Feng-Shui.pdf)** · **[Interactive Web Workbench (GitHub Pages)](https://njuagent.github.io/FengShui-Lean/)**

> **A Formal Algebraic Audit of Classical Chinese Feng Shui in Pure Lean 4** — Zero external dependencies (no Mathlib required), zero `sorry`s, only standard Lean axioms, plus a zero-drift interactive web app whose data is exported directly from the Lean 4 proof kernel.

---

## What Can You Actually Do With This?

**No, this is not a fortune-telling app.** It does not predict fate or promise wealth. Instead, it serves four concrete purposes:

1. **Bug-Free Residential Compass Calculator**: Enter a birth year & gender (Ming Gua), house completion year (Period 1–9), and a smartphone compass bearing (`0°–359°`) to render an overlaid **Xuan Kong Flying Stars × Eight Mansions** 3×3 Luo Shu chart verified directly by Lean 4.
2. **Decision Support Without Rule Anxiety**: Automatically identifies mathematically optimal orientations and side-door layouts for **Period 9 (2024–2043)**—with machine-checked UNSAT/SAT certificates.
3. **Cross-School Fact-Checker**: Exposes exact logical contradictions between classical schools (e.g., why **0 out of 216 charts in 180 years** can satisfy the advertised "Grand Slam" combination, and the exact 24 charts where rival *Five-Yellow* policies flip a house's fate).
4. **Interactive Math & Culture Lab**: Explore why the Luo Shu is the unique 3×3 magic square up to $D_4$, why the 64-entry *Da You Nian* mnemonic is literally 3-bit bitwise XOR on $\mathbb{Z}_2^3$, and why East/West Four Mansions are group cosets.

---

## Headline Machine-Checked Theorems

Every theorem below compiles in pure Lean 4 Core (`v4.14.0`) and is audited by [`VerifyAxioms.lean`](VerifyAxioms.lean):

| Domain | Lean 4 Theorem | What Is Machine-Proved |
| :--- | :--- | :--- |
| **Five Elements** | `WuXing.tongguan_unique` | Every overcoming pair (`x 克 y`) admits a **unique** mediating element (`x 生 m ∧ m 生 y`) |
| **Sexagenary Cycle** | `jiazi_bijective_same_polarity` | Explicit CRT bijection `Fin 60 ≃` same-polarity `(Stem, Branch)` pairs; `liuChong` & `liuHe` commute in $D_{12}$ |
| **Luo Shu** | `luoshu_unique` | Every 3×3 normal magic square has sum 15, center 5, even corners, and equals Luo Shu up to $D_4$ symmetry |
| **Eight Mansions** | `dayounian_eq_xor` | All 64 classical *Da You Nian* entries equal `starOfMask (mansion ^^^ dir)` on `BitVec 3` |
| **East / West Groups** | `auspicious_masks_subgroup`, `east_west_matching` | Auspicious masks form $H = \ker(\text{mid} \oplus \text{bot}) \le \mathbb{Z}_2^3$; East/West Four are the two cosets of $\mathbb{Z}_2^3 / H$ |
| **24 Mountains** | `Mountain24.isYang_eq_formula` | *(Zero axioms)* 24-mountain Three-Yuan polarity equals `xor (even palace) (dragon == earth)` |
| **Period 9 (2024–2043)** | `period9_no_wangShanWangXiang` | Period 1 & Period 9 have **0** WangShanWangXiang and **0** ShangShanXiaShui (12 + 12 double-star charts) |
| **216-Chart Balance** | `distribution_all_periods` | Across all 9 periods × 24 mountains = 216 charts, the 4 patterns split evenly: **54 each** |
| **Sum-to-Ten (合十)** | `heShi_mountain_iff`, `no_mountain_water_heShi` | Necessary & sufficient affine condition for Mountain/Water–Period Sum-to-Ten; Mountain–Water Sum-to-Ten is **impossible** (0/216) |
| **Three-Trigram (三般卦)** | `fumu_implies_shangShanXiaShui`, `lianzhu_implies_shangShanXiaShui` | Global Parent & Consecutive Three-Trigram charts imply ShangShanXiaShui, live only on Kun–Gen / Xun–Qian axes, and vanish in Period 9 |
| **180-Year Grand Slam** | `grandSlam_impossible_180_years`, `wangHeShi_dilemma` | **0 / 216 charts** achieve WangShanWangXiang + Sum-to-Ten + no FuYin/FanYin + auspicious BaZhai front door; all 8 Wang+HeShi charts force either Global FanYin (4) or BaZhai JueMing (4) |
| **Period 9 East UNSAT** | `period9_east_frontDoor_impossible` | East-Group owners in Period 9 have **no** front-door orientation avoiding both BaZhai clash and global FuYin/FanYin (**UNSAT**) |
| **Period 9 Solutions** | `period9_west_golden_exact`, `period9_east_sideDoor_exists` | Exact **6** golden front-door mountains for West Group (Gen–Kun axis) and **5** off-axis side-door breakouts for East Group (Zhen/Xun) |
| **Rival School Diff** | `policy_diff_exact` | Shen's *Five-Yellow follows origin* vs *always forward*: **192** identical, **24** diverging (100% flipping pattern; Period 9 exact 4: 子/癸/午/丁) |

---

## Quick Start

### 1. Build & Verify Proofs in Lean 4

```bash
# Build all modules (zero external deps, completes in seconds)
lake build

# Audit axioms for all 46 theorems (zero sorryAx, zero Lean.ofReduceBool)
lake env lean VerifyAxioms.lean
```

### 2. Run the Interactive CLI

```bash
# Full 216-chart audit report + impossibility theorems + policy diff
lake env lean --run Main.lean

# Personal query: query <birth_year> <male|female> [period 1-9] [sitting mountain]
lake env lean --run Main.lean -- query 2000 male 9 巽
lake env lean --run Main.lean -- query 1995 male 9 丑
```

### 3. Run the Verified Web App Locally

The web frontend loads [`web/verified_data.js`](web/verified_data.js), generated directly by [`FengShui/ExportJson.lean`](FengShui/ExportJson.lean):

```bash
# (Optional) Regenerate verified_data.js from Lean 4
lake env lean --run Main.lean -- export-web

# Serve locally and open http://127.0.0.1:8420/
python3 -m http.server 8420 --bind 127.0.0.1 --directory web
```

---

## Repository Structure

```text
fengshui-lean/
├── FengShui/
│   ├── WuXingGanZhi.lean    # Five Elements (Fin 5), 60 Jiazi CRT bijection, D₁₂ Branches
│   ├── LuoShu.lean          # 3×3 magic square & algebraic D₄ uniqueness proof
│   ├── BaZhai.lean          # Bagua BitVec 3, 64 Da You Nian verses = XOR, coset proof
│   ├── Mountain24.lean      # 24 Mountains, Three-Yuan dragons & parity formula
│   ├── XuanKong.lean        # Fin 9 affine Flying Stars engine & 216-chart theorems
│   ├── Audit.lean           # Ming Gua unification, impossibility theorems & policy diff
│   └── ExportJson.lean      # Zero-drift JS data exporter from Lean 4 kernel
├── web/
│   ├── index.html           # Interactive 24-mountain compass, 9-palace grid & algebra lab
│   ├── styles.css
│   ├── app.js
│   └── verified_data.js     # Auto-generated by Lean 4 (CI-verified byte-for-byte)
├── paper/main.tex           # XeLaTeX source for the typeset paper
├── Formal-Audit-of-Chinese-Feng-Shui.pdf
├── VerifyAxioms.lean        # Standalone axiom audit script
├── Main.lean                # CLI report, personal query & web exporter
└── .github/workflows/ci.yml # Lean build + axiom check + data-sync check + GitHub Pages
```

---

## Scope & Adequacy

- **Correctness (Proved)**: The Lean 4 kernel certifies that given the canonical specifications of *Ba Zhai Ming Jing* (《八宅明镜》) and *Shen's Xuan Kong Xue* (《沈氏玄空学》下卦), every algebraic equivalence, chart classification, impossibility theorem, and cross-school diff holds without exception.
- **Adequacy (Not Claimed)**: A theorem prover cannot establish empirical or metaphysical causation in the physical world. This project eliminates manual calculation errors, mnemonic ambiguity, and hidden contradictions between rule systems; it makes no claim about fortune, wealth, or health.

## License

[MIT](LICENSE)
