import Mathlib.AlgebraicGeometry.AffineScheme
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 线丛 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

/-!
具体线丛的丰沛性。截面在其对应的从结构层出发的映射
局部为同构之处非零。丰沛性是指正张量幂具有一些截面，
其仿射非零邻域覆盖整个拟紧概形
（Stacks Project，定义 01PR）。
张量幂由其多重线性泛性质确定。
-/

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- 将截面视作从结构模出发的态射，取其拉回。 -/
def Ample.LineBundles.pullbackSection {M : Y.Modules} (f : X ⟶ Y) (s : Line.Bundles.structureModule Y ⟶ M) :
    Line.Bundles.structureModule X ⟶ (Scheme.Modules.pullback f).obj M :=
  (Line.Bundles.structureModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map s

/-- 使截面构成局部标架的最大开集。 -/
def Ample.LineBundles.sectionNonvanishing {M : X.Modules} (s : Line.Bundles.structureModule X ⟶ M) : X.Opens :=
  sSup {U : X.Opens | IsIso (Ample.LineBundles.pullbackSection U.ι s)}

/-- 全局可逆截面处处非零。 -/
theorem Ample.LineBundles.sectionNonvanishing_of_isIso {M : X.Modules} (s : Line.Bundles.structureModule X ⟶ M)
    [IsIso s] : Ample.LineBundles.sectionNonvanishing s = ⊤ := by
  apply top_unique
  apply le_sSup
  change IsIso (Ample.LineBundles.pullbackSection (⊤ : X.Opens).ι s)
  dsimp [Ample.LineBundles.pullbackSection]
  infer_instance

/-- 用正次幂截面的仿射非零轨迹刻画丰沛性。 -/
def Line.Bundles.LineBundle.IsAmple (L : Line.Bundles.LineBundle X) : Prop :=
  IsCompact (Set.univ : Set X) ∧
    ∀ x : X, ∃ (n : ℕ) (_ : 0 < n) (P : Line.Bundles.LineBundle X)
      (_ : Tensor.Powers.IsTensorPower L.sheaf n P.sheaf) (s : Line.Bundles.structureModule X ⟶ P.sheaf),
      x ∈ Ample.LineBundles.sectionNonvanishing s ∧ IsAffineOpen (Ample.LineBundles.sectionNonvanishing s)

/-- 仿射概形上的平凡线丛是丰沛的。 -/
theorem Line.Bundles.LineBundle.trivial_isAmple (X : Scheme.{u}) [IsAffine X] : (Line.Bundles.LineBundle.trivial X).IsAmple := by
  refine ⟨isCompact_univ, fun x => ?_⟩
  refine ⟨1, Nat.zero_lt_one, Line.Bundles.LineBundle.trivial X, Tensor.Powers.isTensorPower_one _, 𝟙 _, ?_, ?_⟩
  · change x ∈ @Ample.LineBundles.sectionNonvanishing X (Line.Bundles.structureModule X) (𝟙 _)
    rw [Ample.LineBundles.sectionNonvanishing_of_isIso]
    trivial
  · change IsAffineOpen (@Ample.LineBundles.sectionNonvanishing X (Line.Bundles.structureModule X) (𝟙 _))
    rw [Ample.LineBundles.sectionNonvanishing_of_isIso]
    exact isAffineOpen_top X

/-- 相对丰沛性是指在基的每个仿射开集上均丰沛。 -/
def Line.Bundles.LineBundle.IsRelativelyAmple (L : Line.Bundles.LineBundle X) (f : X ⟶ Y) : Prop :=
  ∀ U : Y.Opens, IsAffineOpen U →
    (Line.Bundles.LineBundle.pullback (f ⁻¹ᵁ U).ι L).IsAmple

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
