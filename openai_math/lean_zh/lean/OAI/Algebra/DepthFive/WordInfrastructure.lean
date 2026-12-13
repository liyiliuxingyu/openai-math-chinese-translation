import OAI.Algebra.DepthFive.WordSum
import OAI.Algebra.DepthFive.RunLayerWeights
import OAI.Algebra.DepthFive.WordLocalProduct
import OAI.Algebra.DepthFive.PathIsolatedWeight
import OAI.Algebra.DepthFive.ScheduleWeightBridge
import OAI.Algebra.DepthFive.LowerSchedule
import OAI.Algebra.DepthFive.WordWeightParameters
import OAI.Algebra.DepthFive.WordWeightBound
import OAI.Algebra.DepthFive.BalancedWordSum
import OAI.Algebra.DepthFive.ActualBalancedWordSum
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! 二阶矩估计所用的典范布尔字、孤立位置
与平衡排布接口。 -/
