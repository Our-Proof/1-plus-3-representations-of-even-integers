import OnePlusThree.R3MiddleNumeric0
import OnePlusThree.R3MiddleNumeric1
import OnePlusThree.R3MiddleNumeric2
import OnePlusThree.R3MiddleNumeric3
import OnePlusThree.R3MiddleNumeric4
import OnePlusThree.R3MiddleNumeric5

namespace OnePlusThree

theorem r3Middle_all_comparisons (i : Fin 6) : (r3MiddleRow i).Comparisons := by
  fin_cases i
  · exact R3MiddleRow0.checked
  · exact R3MiddleRow1.checked
  · exact R3MiddleRow2.checked
  · exact R3MiddleRow3.checked
  · exact R3MiddleRow4.checked
  · exact R3MiddleRow5.checked

end OnePlusThree
