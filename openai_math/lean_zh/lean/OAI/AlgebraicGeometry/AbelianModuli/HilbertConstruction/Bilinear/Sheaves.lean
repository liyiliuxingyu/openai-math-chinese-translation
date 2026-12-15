import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.ProductSheaf
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Tensor.Powers
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 层 -/

namespace OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bilinear.Sheaves

noncomputable section

/-! 模层的双线性映射及其实际张量积的泛性质。 -/

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct

universe u

variable {X : Scheme.{u}}

/-- 截面上的双线性映射，要求与向较小开集的限制相容。 -/
structure SheafBilinearMap (M N P : X.Modules) where
  app (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(P, U)
  naturality {U V : X.Opens} (h : V ⟶ U) (x : Γ(M, U)) (y : Γ(N, U)) :
    P.presheaf.map h.op (app U x y) =
      app V (M.presheaf.map h.op x) (N.presheaf.map h.op y)

namespace SheafBilinearMap

variable {M M' N N' P Q R : X.Modules}

@[ext]
theorem ext {β γ : SheafBilinearMap M N P} (h : ∀ U, β.app U = γ.app U) : β = γ := by
  cases β
  cases γ
  congr
  exact funext h

/-- 将一个双线性映射与其后的模层态射复合。 -/
def postcomp (β : SheafBilinearMap M N P) (f : P ⟶ Q) : SheafBilinearMap M N Q where
  app U := (β.app U).compr₂ (Tensor.Powers.SheafMultilinearMap.homApp f U)
  naturality {U V} h x y :=
    (ConcreteCategory.congr_hom (f.mapPresheaf.naturality h.op) (β.app U x y)).symm.trans
      (congrArg (fun z => f.app V z) (β.naturality h x y))

/-- 对两个自变量分别作预复合。 -/
def precomp (β : SheafBilinearMap M N P) (f : M' ⟶ M) (g : N' ⟶ N) :
    SheafBilinearMap M' N' P where
  app U := (β.app U).compl₁₂ (Tensor.Powers.SheafMultilinearMap.homApp f U) (Tensor.Powers.SheafMultilinearMap.homApp g U)
  naturality {U V} h x y :=
    (β.naturality h (f.app U x) (g.app U y)).trans
      (congrArg₂ (fun a b => β.app V a b)
        (ConcreteCategory.congr_hom (f.mapPresheaf.naturality h.op) x).symm
        (ConcreteCategory.congr_hom (g.mapPresheaf.naturality h.op) y).symm)

@[simp]
theorem postcomp_id (β : SheafBilinearMap M N P) : β.postcomp (𝟙 P) = β := by
  ext U x y
  rfl

theorem postcomp_comp (β : SheafBilinearMap M N P) (f : P ⟶ Q) (g : Q ⟶ R) :
    β.postcomp (f ≫ g) = (β.postcomp f).postcomp g := by
  ext U x y
  rfl

@[simp]
theorem precomp_id (β : SheafBilinearMap M N P) : β.precomp (𝟙 M) (𝟙 N) = β := by
  ext U x y
  rfl

theorem precomp_postcomp (β : SheafBilinearMap M N P) (f : M' ⟶ M) (g : N' ⟶ N)
    (h : P ⟶ Q) :
    (β.postcomp h).precomp f g = (β.precomp f g).postcomp h := by
  ext U x y
  rfl

/-- 从张量预层出发的映射给出它在截面上的双线性公式。 -/
def ofTensorPresheafHom
    (f : PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M.val N.val ⟶ P.val) :
    SheafBilinearMap M N P where
  app U := TensorProduct.curry (f.app (.op U)).hom
  naturality h x y := (PresheafOfModules.naturality_apply f h.op (x ⊗ₜ y)).symm

/-- 截面上的双线性公式定义一个从张量预层出发的映射。 -/
def toTensorPresheafHom (β : SheafBilinearMap M N P) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M.val N.val ⟶ P.val where
  app U := (ModuleCat.ofHom (TensorProduct.lift (β.app U.unop)) :
    ModuleCat.of Γ(X, U.unop) (Γ(M, U.unop) ⊗[Γ(X, U.unop)] Γ(N, U.unop)) ⟶
      ModuleCat.of Γ(X, U.unop) Γ(P, U.unop))
  naturality {_U _V} h := ModuleCat.MonoidalCategory.tensor_ext
    (fun x y => (β.naturality h.unop x y).symm)

/-- 张量预层恰好给出指定的自然双线性映射。 -/
def tensorPresheafHomEquiv (M N P : X.Modules) :
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.presheaf) M.val N.val ⟶ P.val) ≃
      SheafBilinearMap M N P where
  toFun := ofTensorPresheafHom
  invFun := toTensorPresheafHom
  left_inv f := by
    ext U : 1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    rfl
  right_inv β := by
    ext U x y
    rfl

/-- 实际的层张量积表示自然双线性映射。 -/
def tensorHomEquiv (M N P : X.Modules) :
    (Tensor.ProductSheaf.tensorModule M N ⟶ P) ≃ SheafBilinearMap M N P :=
  (Tensor.ProductSheaf.tensorModuleHomEquiv M N P).trans (tensorPresheafHomEquiv M N P)

/-- 让目标层变化，就得到由张量层表示的函子。 -/
def outputFunctor (M N : X.Modules) : X.Modules ⥤ Type u where
  obj P := SheafBilinearMap M N P
  map {P Q} f := TypeCat.ofHom (fun β : SheafBilinearMap M N P => β.postcomp f)
  map_id P := by
    apply ConcreteCategory.ext_apply
    intro β
    exact β.postcomp_id
  map_comp f g := by
    apply ConcreteCategory.ext_apply
    exact fun β => β.postcomp_comp f g

/-- 从张量映射到双线性映射的等价关于目标层是自然的。 -/
theorem tensorHomEquiv_postcomp (f : Tensor.ProductSheaf.tensorModule M N ⟶ P) (h : P ⟶ Q) :
    tensorHomEquiv M N Q (f ≫ h) = (tensorHomEquiv M N P f).postcomp h := by
  have he : Tensor.ProductSheaf.tensorModuleHomEquiv M N Q (f ≫ h) =
      Tensor.ProductSheaf.tensorModuleHomEquiv M N P f ≫ h.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv_naturality_right f h
  change ofTensorPresheafHom (Tensor.ProductSheaf.tensorModuleHomEquiv M N Q (f ≫ h)) = _
  rw [he]
  ext U x y
  rfl

/-- 张量层余表示自然双线性映射函子。 -/
def corepresentable (M N : X.Modules) :
    (outputFunctor M N).CorepresentableBy (Tensor.ProductSheaf.tensorModule M N) where
  homEquiv := tensorHomEquiv M N _
  homEquiv_comp g f := tensorHomEquiv_postcomp f g

end SheafBilinearMap

end

end OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bilinear.Sheaves
