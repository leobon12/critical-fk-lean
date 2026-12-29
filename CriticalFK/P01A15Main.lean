import CriticalFK.P01A08
import CriticalFK.P01A10
import CriticalFK.P01A15
import SubcriticalLimit.A12Skel

set_option autoImplicit false
namespace CriticalFK.P01.A15

theorem main {d : ℕ} [NeZero d] {cmax : ℝ} (hd : 2 ≤ d) :
    CriticalFK.P01.Skel.StA15 d cmax :=
  main_of hd (A08.of_A06 hd (A06.main hd))
    (A10.main_of (A09.main hd)) SubcriticalLimit.A12.stA12

end CriticalFK.P01.A15
