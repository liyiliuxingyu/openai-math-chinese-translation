import OAI.Computability.SolenoidalRecorder.Machines
import OAI.Computability.SolenoidalRecorder.Rules
import OAI.Computability.SolenoidalRecorder.Scans
import OAI.Computability.SolenoidalRecorder.Checkpoints
import OAI.Computability.SolenoidalRecorder.Halting
import OAI.Analysis.SolenoidalShears.Affine
import OAI.Analysis.RecorderRadix.Intervals
import OAI.Analysis.RecorderRadix.Codes
import OAI.Analysis.RecorderRadix.Tape
import OAI.Geometry.RecorderBoxes.Boxes
import OAI.Geometry.RecorderBoxes.Branches
import OAI.Geometry.RecorderBoxes.Placement
import OAI.Geometry.RecorderBoxes.Affine
import OAI.Geometry.RecorderBoxes.Encoding
import OAI.Geometry.RecorderBoxes.InitialCode
import OAI.Analysis.RecorderRadix.Scales
import OAI.Geometry.RecorderBoxes.Bounds
import OAI.Geometry.RecorderBoxes.Rational
import OAI.Geometry.RecorderBoxes.Stages
import OAI.MathematicalPhysics.RecorderFlows.Model
import OAI.MathematicalPhysics.RecorderFlows.Observation
import OAI.MathematicalPhysics.RecorderFlows.Effective
import OAI.MathematicalPhysics.RecorderFlows.Initialized
-- 中文注释副本。仅翻译注释，程序与证明沿用 openai/math@0a7d702。
/-! 记录机的停机、进位制几何、仿射剪切路径与给定初始条件的流体模型的形式化描述。 -/
