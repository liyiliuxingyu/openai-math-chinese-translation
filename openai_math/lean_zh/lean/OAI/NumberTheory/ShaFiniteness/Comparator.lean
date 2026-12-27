/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/-
所复制的 Mathlib 源码由 Edison Xie 和 David Kurniadi Angdinata 编写。版权所有 © 2026 年 Edison Xie，保留所有权利，按 LICENSE 所述的 Apache 2.0 许可证发布。原署名如下。
Copyright (c) 2026 Edison Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, David Kurniadi Angdinata
-/
module
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0364b3e。
public import OAI.NumberTheory.ShaFiniteness
public import OAI.NumberTheory.ShaFiniteness.Continuous
import all OAI.NumberTheory.ShaFiniteness.Continuous

namespace WeierstrassCurve.Affine.Rat

/-- 在连续上同调中，有理数域上椭圆曲线的 Sha 群是有限群。 -/
public theorem finite_tateShafarevich (E : Affine ℚ) [E.IsElliptic] : Finite E.tateShafarevich := by
  have := OAI.NumberTheory.ShaFiniteness.main E inferInstance
  exact Finite.of_injective (toSha E) (toSha_injective E)

end WeierstrassCurve.Affine.Rat
