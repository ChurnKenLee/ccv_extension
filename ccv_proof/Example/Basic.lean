import Mathlib.Tactic.NormNum

namespace Example

/-- A small theorem that confirms Mathlib tactics are available. -/
theorem two_add_two : 2 + 2 = 4 := by
  norm_num

end Example
