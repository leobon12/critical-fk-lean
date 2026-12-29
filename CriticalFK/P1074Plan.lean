import CriticalFK.P1074Outline

/-! Scalar reduction of the contained-cell mean problem. The passage from
fixed tests to all spatial points is proved in P1074Tests/P1074Outline. -/
noncomputable section
set_option autoImplicit false
namespace CriticalFK.P1074

/-- Obtain the scalar law given the addressed cell's window and height.
Use P202.fibre_cell and P202.fibre_joint (P202Fibre), and the recursion in
P38RecursiveLaw; alternatively use P203.ae_generationCells together with
P203.generationLayer_reveals. Transfer through HasFullGibbsLaw and choose
a measurable variance version using N25_1.aemeasurable_greenCov_window.
Only supported tests and stateRecord are requested. -/
def Gap1 : Prop := S43.U6_1a → CellScalars

/-- Prove scalar Gaussian rigidity on a retained subevent. Recover the
Gaussian kernels from ScalarLawOn using uniqueness of characteristic
functions; localize the coarse mean and variance and use exponential
moments to rule out any nonzero difference of means on the subevent.
N44_2Fin.Kn.mean (N44_2FinKnw) supplies moment conversion patterns.
The two events need not coincide. -/
def Gap2 : Prop := RetainedRigidity

/-- Read the integer shift using the candidate recorded mean. Transfer
P38.s43_ae_node_boundaryHeight (P38BoundaryHeight) to the right cell.
On containment the candidate residual has that cell's zero-boundary law:
boundary-chart averages of h-g vanish, whereas those of k converge to
the recorded right height. Their difference reads shift * commonPeriod.
Use P38.boundary_average_mass and measurable boundary charts; select a
measurable version of the resulting integer. -/
def Gap3 : Prop := S43.U6_1a → ShiftReadout

/-- Apply the three scalar interfaces to a fixed test. Transport it between
ambient windows, restrict to the recorded containment/support event,
and shift the candidate scalar mean by the recorded integer. Its variance
then equals the right-cell variance; RetainedRigidity identifies its mean.
Use stateRecord_le_cellRecord and P38.fieldHeightEquiv_apply; retain the
original success event in every integral identity. -/
def Gap4 : Prop :=
  S43.U6_1a → CellScalars → RetainedRigidity → ShiftReadout → TestedMean

/-- The conclusion is exactly the originally assigned gap. -/
theorem Gap4_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    P1012.Gap4 :=
  Gap4_outline h1 h2 h3 h4

end CriticalFK.P1074
