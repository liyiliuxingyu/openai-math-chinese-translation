import OAI.Computability.IntegerMultiplication.Foundation
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! # 纸带条数固定的整数乘法

将 OpenAI 的论文 *低于 n log n 时间的整数乘法* 中的主定理形式化。
导入的各模块给出了有限字母表多带机的完整构造。
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

theorem sub_nlogn_integer_multiplication : IntegerMultiplication.Goal := IntegerMultiplication.multiplication

end IntegerMultiplication
end Computability
end OAI
