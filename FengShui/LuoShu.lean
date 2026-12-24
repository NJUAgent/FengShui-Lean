/-!
# 洛书九宫的唯一性定理（Uniqueness of the Luo Shu）

戴九履一，左三右七，二四为肩，六八为足，五居中央：
```
  4  9  2
  3  5  7
  8  1  6
```

本文件证明：在正方形的 8 种对称变换（二面体群 `D₄`：旋转与镜面翻转）同构意义下，
**洛书是唯一的 3×3 正规幻方**。
整个证明纯代数演绎，无需暴力枚举 `9! = 362880` 种排列，毫秒级通过 Lean 4 内核验证。
-/

namespace FengShui

/-- 3×3 九宫格（行主序：`a00` 为左上巽宫，`a01` 为中上离宫，`a02` 为右上坤宫……）。 -/
structure Grid where
  a00 : Nat
  a01 : Nat
  a02 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 传统洛书九宫（上南下北、左东右西：巽4 离9 坤2 / 震3 中5 兑7 / 艮8 坎1 乾6）。 -/
def luoShu : Grid :=
  { a00 := 4, a01 := 9, a02 := 2
    a10 := 3, a11 := 5, a12 := 7
    a20 := 8, a21 := 1, a22 := 6 }

def Grid.cells (g : Grid) : List Nat :=
  [g.a00, g.a01, g.a02, g.a10, g.a11, g.a12, g.a20, g.a21, g.a22]

/-- 九宫格具有指定幻和 `s` 的正规幻方性质。 -/
structure IsMagicWithSum (g : Grid) (s : Nat) : Prop where
  is_perm : g.cells.Perm [1, 2, 3, 4, 5, 6, 7, 8, 9]
  row0 : g.a00 + g.a01 + g.a02 = s
  row1 : g.a10 + g.a11 + g.a12 = s
  row2 : g.a20 + g.a21 + g.a22 = s
  col0 : g.a00 + g.a10 + g.a20 = s
  col1 : g.a01 + g.a11 + g.a21 = s
  col2 : g.a02 + g.a12 + g.a22 = s
  diag1 : g.a00 + g.a11 + g.a22 = s
  diag2 : g.a02 + g.a11 + g.a20 = s

/-- 3×3 正规幻方：九格是 `1..9` 的排列，且存在某个幻和 `s` 使三行、三列、两条对角线之和皆为 `s`。 -/
def IsNormalMagicSquare (g : Grid) : Prop :=
  ∃ s : Nat, IsMagicWithSum g s

/-- 洛书确实是一个幻和为 15 的 3×3 正规幻方。 -/
theorem luoShu_is_magic : IsNormalMagicSquare luoShu :=
  ⟨15, {
    is_perm := by decide
    row0 := rfl
    row1 := rfl
    row2 := rfl
    col0 := rfl
    col1 := rfl
    col2 := rfl
    diag1 := rfl
    diag2 := rfl
  }⟩

/-! ## 正方形对称群 D₄ 的作用 -/

/-- 顺时针旋转 90°。 -/
def Grid.rot90 (g : Grid) : Grid :=
  { a00 := g.a20, a01 := g.a10, a02 := g.a00
    a10 := g.a21, a11 := g.a11, a12 := g.a01
    a20 := g.a22, a21 := g.a12, a22 := g.a02 }

/-- 沿主对角线（`a00–a22`）镜面转置。 -/
def Grid.transpose (g : Grid) : Grid :=
  { a00 := g.a00, a01 := g.a10, a02 := g.a20
    a10 := g.a01, a11 := g.a11, a12 := g.a21
    a20 := g.a02, a21 := g.a12, a22 := g.a22 }

/-- 正方形的 8 种对称变换（二面体群 `D₄`）。 -/
inductive SymD4 where
  | id
  | r90
  | r180
  | r270
  | refl
  | refl_r90
  | refl_r180
  | refl_r270
  deriving DecidableEq, Repr

def applySym : SymD4 → Grid → Grid
  | .id        => fun g => g
  | .r90       => fun g => g.rot90
  | .r180      => fun g => g.rot90.rot90
  | .r270      => fun g => g.rot90.rot90.rot90
  | .refl      => fun g => g.transpose
  | .refl_r90  => fun g => g.rot90.transpose
  | .refl_r180 => fun g => g.rot90.rot90.transpose
  | .refl_r270 => fun g => g.rot90.rot90.rot90.transpose

private theorem perm_of_cells_rot90 (g : Grid) : g.rot90.cells.Perm g.cells := by
  simp only [Grid.cells, Grid.rot90]
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20, g.a10]) (a := g.a00)
    (l₂ := [g.a21, g.a11, g.a01, g.a22, g.a12, g.a02])) ?_
  refine List.Perm.cons g.a00 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20, g.a10, g.a21, g.a11]) (a := g.a01)
    (l₂ := [g.a22, g.a12, g.a02])) ?_
  refine List.Perm.cons g.a01 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20, g.a10, g.a21, g.a11, g.a22, g.a12])
    (a := g.a02) (l₂ := [])) ?_
  refine List.Perm.cons g.a02 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20]) (a := g.a10)
    (l₂ := [g.a21, g.a11, g.a22, g.a12])) ?_
  refine List.Perm.cons g.a10 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20, g.a21]) (a := g.a11)
    (l₂ := [g.a22, g.a12])) ?_
  refine List.Perm.cons g.a11 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20, g.a21, g.a22]) (a := g.a12)
    (l₂ := [])) ?_
  exact List.Perm.cons g.a12 (List.Perm.refl _)

private theorem perm_of_cells_transpose (g : Grid) : g.transpose.cells.Perm g.cells := by
  simp only [Grid.cells, Grid.transpose]
  refine List.Perm.cons g.a00 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a10, g.a20]) (a := g.a01)
    (l₂ := [g.a11, g.a21, g.a02, g.a12, g.a22])) ?_
  refine List.Perm.cons g.a01 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a10, g.a20, g.a11, g.a21]) (a := g.a02)
    (l₂ := [g.a12, g.a22])) ?_
  refine List.Perm.cons g.a02 ?_
  refine List.Perm.cons g.a10 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20]) (a := g.a11)
    (l₂ := [g.a21, g.a12, g.a22])) ?_
  refine List.Perm.cons g.a11 ?_
  refine List.Perm.trans (List.perm_middle (l₁ := [g.a20, g.a21]) (a := g.a12)
    (l₂ := [g.a22])) ?_
  exact List.Perm.cons g.a12 (List.Perm.refl _)

theorem isMagicWithSum_rot90 {g : Grid} {s : Nat} (h : IsMagicWithSum g s) :
    IsMagicWithSum g.rot90 s where
  is_perm := (perm_of_cells_rot90 g).trans h.is_perm
  row0 := by dsimp [Grid.rot90]; have := h.col0; omega
  row1 := by dsimp [Grid.rot90]; have := h.col1; omega
  row2 := by dsimp [Grid.rot90]; have := h.col2; omega
  col0 := by dsimp [Grid.rot90]; have := h.row2; omega
  col1 := by dsimp [Grid.rot90]; have := h.row1; omega
  col2 := by dsimp [Grid.rot90]; have := h.row0; omega
  diag1 := by dsimp [Grid.rot90]; have := h.diag2; omega
  diag2 := by dsimp [Grid.rot90]; have := h.diag1; omega

theorem isMagicWithSum_transpose {g : Grid} {s : Nat} (h : IsMagicWithSum g s) :
    IsMagicWithSum g.transpose s where
  is_perm := (perm_of_cells_transpose g).trans h.is_perm
  row0 := h.col0
  row1 := h.col1
  row2 := h.col2
  col0 := h.row0
  col1 := h.row1
  col2 := h.row2
  diag1 := h.diag1
  diag2 := by dsimp [Grid.transpose]; have := h.diag2; omega

theorem isMagic_applySym (s : SymD4) {g : Grid} (h : IsNormalMagicSquare g) :
    IsNormalMagicSquare (applySym s g) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  cases s with
  | id => exact hm
  | r90 => exact isMagicWithSum_rot90 hm
  | r180 => exact isMagicWithSum_rot90 (isMagicWithSum_rot90 hm)
  | r270 => exact isMagicWithSum_rot90 (isMagicWithSum_rot90 (isMagicWithSum_rot90 hm))
  | refl => exact isMagicWithSum_transpose hm
  | refl_r90 => exact isMagicWithSum_transpose (isMagicWithSum_rot90 hm)
  | refl_r180 => exact isMagicWithSum_transpose (isMagicWithSum_rot90 (isMagicWithSum_rot90 hm))
  | refl_r270 =>
      exact isMagicWithSum_transpose
        (isMagicWithSum_rot90 (isMagicWithSum_rot90 (isMagicWithSum_rot90 hm)))

/-! ## 核心代数引理与唯一性证明 -/

private theorem perm_sum_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- 九格之和必为 45。 -/
theorem cells_sum_45 {g : Grid} {s : Nat} (h : IsMagicWithSum g s) :
    g.a00 + g.a01 + g.a02 + g.a10 + g.a11 + g.a12 + g.a20 + g.a21 + g.a22 = 45 := by
  have hs := perm_sum_eq h.is_perm
  simp [Grid.cells] at hs
  omega

/-- **幻和必为 15**。 -/
theorem magic_sum_eq_15 {g : Grid} {s : Nat} (h : IsMagicWithSum g s) : s = 15 := by
  have hsum := cells_sum_45 h
  have hr0 := h.row0; have hr1 := h.row1; have hr2 := h.row2
  omega

/-- **五必居中央**（过中宫的四条线之和为 `4 × 15 = 60 = 45 + 3 × a11`）。 -/
theorem center_eq_5 {g : Grid} (h : IsNormalMagicSquare g) : g.a11 = 5 := by
  obtain ⟨s, hm⟩ := h
  have hs := magic_sum_eq_15 hm
  have hsum := cells_sum_45 hm
  have hr1 := hm.row1; have hc1 := hm.col1; have hd1 := hm.diag1; have hd2 := hm.diag2
  omega

private theorem mem_1to9 {g : Grid} {s : Nat} (h : IsMagicWithSum g s) {x : Nat}
    (hx : x ∈ g.cells) : 1 ≤ x ∧ x ≤ 9 := by
  have hm : x ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := h.is_perm.mem_iff.mp hx
  simp at hm
  omega

private theorem cells_nodup {g : Grid} {s : Nat} (h : IsMagicWithSum g s) : g.cells.Nodup := by
  have hnd : ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat).Nodup := by decide
  exact h.is_perm.nodup_iff.mpr hnd

/-- 按索引从 `Nodup` 列表中提取任意两格互不相等（避免把全部 36 条不等式同时塞入局部上下文）。 -/
private theorem nodup_getElem_ne {l : List Nat} (h : l.Nodup) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i] ≠ l[j] := by
  induction h with
  | nil => intro i _ hi; cases hi
  | @cons a t ha _ ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact ha _ (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) rfl
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact ha _ (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) rfl
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (fun h => hij (congrArg Nat.succ h))

private theorem cellNe {g : Grid} {s : Nat} (h : IsMagicWithSum g s)
    (i j : Fin 9) (hij : i ≠ j := by decide) :
    g.cells[i.val]'(by simp [Grid.cells]) ≠
    g.cells[j.val]'(by simp [Grid.cells]) :=
  nodup_getElem_ne (cells_nodup h) _ _ (fun heq => hij (Fin.ext heq))

private theorem pair_sum_14 {x y : Nat} (hx : 1 ≤ x ∧ x ≤ 9) (hy : 1 ≤ y ∧ y ≤ 9)
    (hsum : x + y = 14) (hne : x ≠ y) (hx9 : x ≠ 9) (hy9 : y ≠ 9) :
    (x = 6 ∧ y = 8) ∨ (x = 8 ∧ y = 6) := by omega

private theorem pair_sum_12 {x y : Nat} (hx : 1 ≤ x ∧ x ≤ 9) (hy : 1 ≤ y ∧ y ≤ 9)
    (hsum : x + y = 12) (hne : x ≠ y) (hx5 : x ≠ 5) (hx3 : x ≠ 3) (hx7 : x ≠ 7)
    (hy3 : y ≠ 3) (hy7 : y ≠ 7) :
    (x = 4 ∧ y = 8) ∨ (x = 8 ∧ y = 4) := by omega

private theorem pair_sum_8 {x y : Nat} (hx : 1 ≤ x ∧ x ≤ 9) (hy : 1 ≤ y ∧ y ≤ 9)
    (hsum : x + y = 8) (hne : x ≠ y) (hx5 : x ≠ 5) (hx3 : x ≠ 3) (hx7 : x ≠ 7)
    (hy3 : y ≠ 3) (hy7 : y ≠ 7) :
    (x = 2 ∧ y = 6) ∨ (x = 6 ∧ y = 2) := by omega

private theorem pair_sum_6 {x y : Nat} (hx : 1 ≤ x ∧ x ≤ 9) (hy : 1 ≤ y ∧ y ≤ 9)
    (hsum : x + y = 6) (hne : x ≠ y) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) := by omega

/-- 两变量小引理：排除了 `5` 以及 `{c, 10 - c}` 后，和为 `15 - c` 的不重复二元组在 `c ∈ {1, 3, 7, 9}` 时唯一，
因此角位不可能同时拥有两条互相不交的和为 `15 - c` 的边。 -/
private theorem odd_corner_impossible {x y u v c : Nat}
    (hx : 1 ≤ x ∧ x ≤ 9) (hy : 1 ≤ y ∧ y ≤ 9)
    (hu : 1 ≤ u ∧ u ≤ 9) (hv : 1 ≤ v ∧ v ≤ 9)
    (hxy : x + y = 15 - c) (huv : u + v = 15 - c)
    (hne_xy : x ≠ y) (hne_uv : u ≠ v)
    (hne_xu : x ≠ u) (hne_xv : x ≠ v) (hne_yu : y ≠ u) (hne_yv : y ≠ v)
    (hx5 : x ≠ 5) (hy5 : y ≠ 5) (hu5 : u ≠ 5) (hv5 : v ≠ 5)
    (hxc : x ≠ c) (hyc : y ≠ c) (huc : u ≠ c) (hvc : v ≠ c)
    (hx10 : x ≠ 10 - c) (hy10 : y ≠ 10 - c) (hu10 : u ≠ 10 - c) (hv10 : v ≠ 10 - c)
    (hodd : c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 9) : False := by
  rcases hodd with rfl | rfl | rfl | rfl
  · rcases pair_sum_14 hx hy hxy hne_xy hx10 hy10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases pair_sum_14 hu hv huv hne_uv hu10 hv10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact hne_xu rfl | exact hne_xv rfl
  · rcases pair_sum_12 hx hy hxy hne_xy hx5 hxc hx10 hyc hy10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases pair_sum_12 hu hv huv hne_uv hu5 huc hu10 hvc hv10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact hne_xu rfl | exact hne_xv rfl
  · rcases pair_sum_8 hx hy hxy hne_xy hx5 hx10 hxc hy10 hyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases pair_sum_8 hu hv huv hne_uv hu5 hu10 huc hv10 hvc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact hne_xu rfl | exact hne_xv rfl
  · rcases pair_sum_6 hx hy hxy hne_xy hx10 hy10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases pair_sum_6 hu hv huv hne_uv hu10 hv10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact hne_xu rfl | exact hne_xv rfl

/-- **四角必为偶数（二、四、六、八为肩足）**：左上角 `a00` 只能取 `{2, 4, 6, 8}`。 -/
theorem corner00_even {g : Grid} {s : Nat} (h : IsMagicWithSum g s) :
    g.a00 = 2 ∨ g.a00 = 4 ∨ g.a00 = 6 ∨ g.a00 = 8 := by
  have hs := magic_sum_eq_15 h
  have hc : g.a11 = 5 := center_eq_5 ⟨s, h⟩
  have hb00 := mem_1to9 h (x := g.a00) (by simp [Grid.cells])
  have hne00_11 : g.a00 ≠ g.a11 := cellNe h 0 4
  have hcases : (g.a00 = 2 ∨ g.a00 = 4 ∨ g.a00 = 6 ∨ g.a00 = 8) ∨
      (g.a00 = 1 ∨ g.a00 = 3 ∨ g.a00 = 7 ∨ g.a00 = 9) := by omega
  rcases hcases with heven | hodd
  · exact heven
  · exfalso
    have h0102 : g.a01 + g.a02 = 15 - g.a00 := by have := h.row0; omega
    have h1020 : g.a10 + g.a20 = 15 - g.a00 := by have := h.col0; omega
    have h22 : g.a22 = 10 - g.a00 := by have := h.diag1; omega
    exact odd_corner_impossible
      (mem_1to9 h (x := g.a01) (by simp [Grid.cells]))
      (mem_1to9 h (x := g.a02) (by simp [Grid.cells]))
      (mem_1to9 h (x := g.a10) (by simp [Grid.cells]))
      (mem_1to9 h (x := g.a20) (by simp [Grid.cells]))
      h0102 h1020
      (cellNe h 1 2) (cellNe h 3 6)
      (cellNe h 1 3) (cellNe h 1 6) (cellNe h 2 3) (cellNe h 2 6)
      (hc ▸ cellNe h 1 4) (hc ▸ cellNe h 2 4) (hc ▸ cellNe h 3 4) (hc ▸ cellNe h 6 4)
      (cellNe h 1 0) (cellNe h 2 0) (cellNe h 3 0) (cellNe h 6 0)
      (h22 ▸ cellNe h 1 8) (h22 ▸ cellNe h 2 8) (h22 ▸ cellNe h 3 8) (h22 ▸ cellNe h 6 8)
      hodd

/-- 四个角分别必为偶数。 -/
theorem all_corners_even {g : Grid} {s : Nat} (h : IsMagicWithSum g s) :
    (g.a00 = 2 ∨ g.a00 = 4 ∨ g.a00 = 6 ∨ g.a00 = 8) ∧
    (g.a02 = 2 ∨ g.a02 = 4 ∨ g.a02 = 6 ∨ g.a02 = 8) ∧
    (g.a22 = 2 ∨ g.a22 = 4 ∨ g.a22 = 6 ∨ g.a22 = 8) ∧
    (g.a20 = 2 ∨ g.a20 = 4 ∨ g.a20 = 6 ∨ g.a20 = 8) := by
  refine ⟨corner00_even h, ?_, ?_, ?_⟩
  · simpa [Grid.rot90] using
      corner00_even (isMagicWithSum_rot90 (isMagicWithSum_rot90 (isMagicWithSum_rot90 h)))
  · simpa [Grid.rot90] using corner00_even (isMagicWithSum_rot90 (isMagicWithSum_rot90 h))
  · simpa [Grid.rot90] using corner00_even (isMagicWithSum_rot90 h)

/-- 一旦固定左上角为 4、右上角为 2，整个幻方唯一确定为洛书。 -/
theorem eq_luoShu_of_a00_4_a02_2 {g : Grid} {s : Nat} (h : IsMagicWithSum g s)
    (h00 : g.a00 = 4) (h02 : g.a02 = 2) : g = luoShu := by
  have hs := magic_sum_eq_15 h
  have hc : g.a11 = 5 := center_eq_5 ⟨s, h⟩
  have hr0 := h.row0; have hr1 := h.row1; have hr2 := h.row2
  have hc0 := h.col0; have hc1 := h.col1; have hc2 := h.col2
  have hd1 := h.diag1; have hd2 := h.diag2
  have ha01 : g.a01 = 9 := by omega
  have ha22 : g.a22 = 6 := by omega
  have ha20 : g.a20 = 8 := by omega
  have ha10 : g.a10 = 3 := by omega
  have ha12 : g.a12 = 7 := by omega
  have ha21 : g.a21 = 1 := by omega
  cases g
  simp_all [luoShu]

/-- 若某正规幻方左上角为 4，则原方或其转置必为洛书。 -/
private theorem eq_luoShu_or_transpose {g : Grid} {s : Nat} (h : IsMagicWithSum g s)
    (h00 : g.a00 = 4) : g = luoShu ∨ g.transpose = luoShu := by
  have hs := magic_sum_eq_15 h
  have hc : g.a11 = 5 := center_eq_5 ⟨s, h⟩
  have h22 : g.a22 = 6 := by have := h.diag1; omega
  have h02_20 : g.a02 + g.a20 = 10 := by have := h.diag2; omega
  have ⟨_, h02e, _, _⟩ := all_corners_even h
  have ne00_02 : g.a00 ≠ g.a02 := cellNe h 0 2
  have ne02_22 : g.a02 ≠ g.a22 := cellNe h 2 8
  have h02_cases : g.a02 = 2 ∨ g.a02 = 8 := by omega
  rcases h02_cases with h2 | h8
  · exact Or.inl (eq_luoShu_of_a00_4_a02_2 h h00 h2)
  · right
    have h20 : g.a20 = 2 := by omega
    exact eq_luoShu_of_a00_4_a02_2 (isMagicWithSum_transpose h)
      (by simpa [Grid.transpose]) (by simpa [Grid.transpose])

/-- **洛书唯一性定理**：任意 3×3 正规幻方，都可以通过正方形对称群 `D₄` 中的某个变换化为洛书。 -/
theorem luoshu_unique (g : Grid) (h : IsNormalMagicSquare g) :
    ∃ s : SymD4, applySym s g = luoShu := by
  obtain ⟨m, hm⟩ := h
  have hs := magic_sum_eq_15 hm
  have hc : g.a11 = 5 := center_eq_5 ⟨m, hm⟩
  have hd1 : g.a00 + g.a22 = 10 := by have := hm.diag1; omega
  have hd2 : g.a02 + g.a20 = 10 := by have := hm.diag2; omega
  have ⟨h00e, h02e, _, _⟩ := all_corners_even hm
  have ne00_02 : g.a00 ≠ g.a02 := cellNe hm 0 2
  have ne02_22 : g.a02 ≠ g.a22 := cellNe hm 2 8
  -- 对角两两之和为 10，故 {a00, a22} 与 {a02, a20} 恰为 {2, 8} 和 {4, 6}，必有一角为 4
  have has4 : g.a00 = 4 ∨ g.a20 = 4 ∨ g.a22 = 4 ∨ g.a02 = 4 := by
    rcases h00e with h00 | h00 | h00 | h00
    · rcases h02e with h02 | h02 | h02 | h02 <;> omega
    · exact Or.inl h00
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · rcases h02e with h02 | h02 | h02 | h02 <;> omega
  rcases has4 with h4 | h4 | h4 | h4
  · rcases eq_luoShu_or_transpose hm h4 with eq | eq
    · exact ⟨.id, eq⟩
    · exact ⟨.refl, eq⟩
  · rcases eq_luoShu_or_transpose (isMagicWithSum_rot90 hm) (by simpa [Grid.rot90]) with eq | eq
    · exact ⟨.r90, eq⟩
    · exact ⟨.refl_r90, eq⟩
  · rcases eq_luoShu_or_transpose (isMagicWithSum_rot90 (isMagicWithSum_rot90 hm))
      (by simpa [Grid.rot90]) with eq | eq
    · exact ⟨.r180, eq⟩
    · exact ⟨.refl_r180, eq⟩
  · rcases eq_luoShu_or_transpose
      (isMagicWithSum_rot90 (isMagicWithSum_rot90 (isMagicWithSum_rot90 hm)))
      (by simpa [Grid.rot90]) with eq | eq
    · exact ⟨.r270, eq⟩
    · exact ⟨.refl_r270, eq⟩

end FengShui
