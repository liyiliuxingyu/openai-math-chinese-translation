/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license.
Authors: OpenAI
-/
import OAI.AlgebraicGeometry.CartierSections.ChartCompactness
import OAI.AlgebraicGeometry.CartierSections.RetractionBounds
import OAI.AlgebraicGeometry.CartierSections.LocalMultiplier
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-!
# 单项式收缩映射的局部代数

*Fano 型收缩的一致 Cartier 截面* 第 E 节的局部结果，
包括代数幂级数的次数界与孤立喷射、闭平展坐标图中的形式坐标、
单项式赋值及其到分式域的延拓，以及归一化锥在
逐点求值拓扑下的紧性。局部乘子代数刻画了
主理想之和以及对除子系数取整后
所定义的凸区域。
-/
