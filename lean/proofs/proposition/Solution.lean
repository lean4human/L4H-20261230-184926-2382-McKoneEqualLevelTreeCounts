import Target
import P2382.Burnside
import P2382.Calc1
import P2382.Calc2
import P2382.TreeBridge

theorem wishpool_solution : wishpool_target_prop := by
  intro i
  rw [mcKoneCount_eq_mcKoneCalc (i.val + 1) (Nat.succ_pos i.val)]
  fin_cases i
  · exact calc_1
  · exact calc_2
  · exact calc_3
  · exact calc_4
  · exact calc_5
  · exact calc_6
  · exact calc_7
  · exact calc_8
  · exact calc_9
  · exact calc_10
  · exact calc_11
  · exact calc_12
  · exact calc_13
  · exact calc_14
  · exact calc_15
  · exact calc_16
  · exact calc_17
  · exact calc_18
  · exact calc_19
  · exact calc_20
  · exact calc_21
  · exact calc_22
  · exact calc_23
  · exact calc_24
  · exact calc_25
  · exact calc_26
  · exact calc_27
  · exact calc_28
  · exact calc_29
  · exact calc_30
  · exact calc_31
  · exact calc_32
  · exact calc_33
  · exact calc_34
  · exact calc_35
  · exact calc_36
  · exact calc_37
  · exact calc_38
  · exact calc_39
  · exact calc_40
  · exact calc_41
  · exact calc_42
  · exact calc_43
  · exact calc_44
  · exact calc_45
