import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Coefficient.ModulePresheafFunctor
import Mathlib.AlgebraicGeometry.Modules.Sheaf
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@25d68c0。
/-! # 推前与拉回的细化 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PushforwardPullbackRefinement

noncomputable section

/-! 在固定目标上对一个概形作细化，会得到从模的直像到拉回模的直像的实际映射。它的取值由拉回伴随的单位给出。 -/
open _root_.CategoryTheory _root_.AlgebraicGeometry
universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

def pushforwardPullbackRefinementMap (M : Y.Modules) :
    (Scheme.Modules.pushforward g).obj M ⟶
      (Scheme.Modules.pushforward (f ≫ g)).obj ((Scheme.Modules.pullback f).obj M) :=
  (Scheme.Modules.pushforward g).map ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
    (Scheme.Modules.pushforwardComp f g).hom.app ((Scheme.Modules.pullback f).obj M)

theorem pushforwardPullbackRefinementMap_apply (M : Y.Modules) (U : Z.Opens)
    (m : Γ(M, g ⁻¹ᵁ U)) :
    (pushforwardPullbackRefinementMap f g M).app U m =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app (g ⁻¹ᵁ U) m := rfl

theorem pushforwardPullbackRefinementMap_naturality {M N : Y.Modules} (a : M ⟶ N) :
    (Scheme.Modules.pushforward g).map a ≫ pushforwardPullbackRefinementMap f g N =
      pushforwardPullbackRefinementMap f g M ≫
        (Scheme.Modules.pushforward (f ≫ g)).map ((Scheme.Modules.pullback f).map a) := by
  have hu : a ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map a) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a
  dsimp only [pushforwardPullbackRefinementMap]
  rw [← Category.assoc, ← Functor.map_comp, hu, Functor.map_comp, Category.assoc]
  exact congrArg
    (fun k => (Scheme.Modules.pushforward g).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) ≫ k)
    ((Scheme.Modules.pushforwardComp f g).hom.naturality ((Scheme.Modules.pullback f).map a))

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.PushforwardPullbackRefinement
