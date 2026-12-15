import CCV.MixedCursor.Ends
import CCV.SeedCursor.Bank

namespace CCV.SeedCursor

/-- Physical mixed initial bank, including the single-gate empty case. -/
def boot (A : MixedCursor.Arithmetic) : MixedCursor.Boot where
  bank := bank A
  models := bank_models A

#print axioms boot

end CCV.SeedCursor
