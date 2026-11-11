-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighReference
import SilverAudit.QuadraticLinear

namespace SilverAudit.High
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem x_closed_form : ∀ i j,
    x i j = q * grad 7 j + Q2.sum 7 (fun k =>
      if i.val ≤ k.val then tau k * grad k.castSucc j else 0) := by decide +kernel

end SilverAudit.High
