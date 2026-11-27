import LeanCert.Tactic.IntervalAuto.PointIneq

/-- Verify a paper decimal inequality by certified interval arithmetic in the kernel. -/
macro "r3_decimal" : tactic =>
  `(tactic| set_option leancert.trust "kernel" in interval_decide)
