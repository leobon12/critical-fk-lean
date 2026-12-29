import CriticalFK.I01StatementsFinite
import CriticalFK.S19

/-! Closed balanced-disk and spine statements. The code, recursion and law
are the fixed exact disk interpreter; no owner-supplied realization is left. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.I01

/-- L10.1, p.173. from: MedianExponentBound. -/
def L10_1 : Prop := S19.L10_1
/-- Heat-box estimate, p.173. from: pinned GFF heat covariance. General analytic lemma. -/
def U10_1_coldboxes : Prop := S19.U10_1_coldboxes
/-- Median step, p.173. from: U10_1_coldboxes, the LFPP crossing definition. -/
def MedianExponentBound : Prop := S19.MedianExponentBound
/-- Clock, p.173. from: F05 peeling clock asymptotics. -/
def U10_2_clock : Prop := S19.U10_2_clock

/-- L10.3 access, p.173. from: D10_2, DiskEncoding, exact root surgery.
The same deterministic reader is used at every perimeter. -/
def AncestralAccess : Prop := ∃ J : ℕ, ∀ p,
  ∀ᵐ x ∂diskLaw p, S19.TutteAccess x.1 ((diskRealization p).recursion x) J
/-- L10.3, p.173. from: D10_2,AncestralAccess. -/
def L10_3 : Prop := D10_2 ∧ AncestralAccess

/-- Stopped likelihood, pp.173–174. from: S03 critical disk factorization. -/
def U10_4_likelihood : Prop := S19.U10_4_likelihood
/-- Stopped domination, p.174. from: U10_4_likelihood. -/
def StoppedDomination : Prop := S19.StoppedDomination
/-- Fresh fillings, p.174. from: D10_2,DiskEncoding,S03 critical disk gluing.
All full filling events are tested on the fixed realization. -/
def StoppedFreshness : Prop :=
  (∀ p > 0, IsProbabilityMeasure (S19.wordLaw p)) ∧
  (∀ p > 0, ∀ w, S19.wordMass p w ≠ 0 →
    IsProbabilityMeasure (S19.freshFillings (F14.children p w))) ∧
  ∀ p > 0, ∀ w, ∀ C : Set S19.FillingState, MeasurableSet C →
    (diskLaw p) {x | (S19.balancedSegment ((diskRealization p).code x)).word = w ∧
      (diskRealization p).fillings x ∈ C} =
      S19.wordMass p w * S19.freshFillingState (F14.children p w) C
/-- L10.4, pp.173–174. from: D10_2,StoppedDomination,StoppedFreshness. -/
def L10_4 : Prop := D10_2 ∧ StoppedDomination ∧ StoppedFreshness

/-- Volume, p.174. from: critical disk partition derivatives. -/
def U10_5_volume : Prop := S19.U10_5_volume
/-- Killed volume kernel, p.174. from: L10_4,U10_5_volume. -/
def U10_5_kernel : Prop := S19.U10_5_kernel
/-- Telescope, p.174. from: exact balanced word recursion. -/
def U10_5_telescope : Prop := S19.U10_5_telescope
/-- Generator, pp.174–175. from: U10_5_telescope, raw step asymptotics. -/
def U10_5_generator : Prop := S19.U10_5_generator
/-- Moment transfer, p.175. from: U10_5_volume,U10_5_generator,L10_4. -/
def U10_5_moment_transfer : Prop := S19.U10_5_moment_transfer
/-- Spine moments, p.175. from: U10_5_kernel,U10_5_moment_transfer. -/
def SpineMomentConclusion : Prop := S19.SpineMomentConclusion
/-- L10.5, pp.174–175. from: U10_5_volume,SpineMomentConclusion. -/
def L10_5 : Prop := S19.L10_5
/-- First hit, p.175. from: U10_5_kernel,U10_5_volume. -/
def U10_6_firsthit : Prop := S19.U10_6_firsthit
/-- General killed-kernel tilt, p.175. from: logarithmic moments and stopping. -/
def U10_6_tilt : Prop := S19.U10_6_tilt
/-- General killed-kernel visit tail, p.176. from: U10_6_tilt. -/
def U10_6_visittail : Prop := S19.U10_6_visittail
/-- Many-to-one identity, p.176. from: U10_5_kernel,U10_5_volume. -/
def U10_6_manytoone : Prop := S19.U10_6_manytoone
/-- Crossing tightness, pp.175–176. from: L10_5,U10_6_firsthit. -/
def CrossingTight : Prop := S19.CrossingTight
/-- Expected band counts, p.176. from: U10_6_manytoone,U10_6_visittail. -/
def ExpectedBandCounts : Prop := S19.ExpectedBandCounts
/-- All ancestries, p.176. from: U10_6_manytoone,U10_6_visittail. -/
def SimultaneousAncestry : Prop := S19.SimultaneousAncestry
/-- P10.6, pp.175–176. from: CrossingTight,ExpectedBandCounts,SimultaneousAncestry. -/
def P10_6 : Prop := S19.P10_6
/-- Original rooted degree tails, p.176. from: rooted FK edge splitting. -/
def U10_7_degree : Prop := S19.U10_7_degree
/-- Marginal reservoir transfer, p.176. from: fixed-area disk density bound. -/
def MarginalVolumeTransfer : Prop := S19.MarginalVolumeTransfer
/-- Deterministic primal joins, p.176. from: original primal/dual incidence. -/
def LocalPrimalJoins : Prop := S19.LocalPrimalJoins
/-- L10.7, p.176. from: MarginalVolumeTransfer,LocalPrimalJoins,U10_7_degree. -/
def L10_7 : Prop := S19.L10_7
/-- Parameter choice, pp.176–177. from: L10_1,E9_13_actual,U10_2_clock. -/
def U10_8_parameters : Prop := S19.U10_8_parameters
/-- Countable recursion-tree carrier, p.173. from: finite occurrence encoding. -/
def TreeCodeCountable : Prop := S19.TreeCodeCountable

theorem L10_1_of (h : MedianExponentBound) : L10_1 := S19.L10_1_of h
theorem L10_3_of (h : D10_2) (g : AncestralAccess) : L10_3 := ⟨h,g⟩
theorem L10_4_of (h : D10_2) (g : StoppedDomination) (k : StoppedFreshness) :
    L10_4 := ⟨h,g,k⟩
theorem L10_5_of (h : U10_5_volume) (g : SpineMomentConclusion) : L10_5 :=
  S19.L10_5_of h g
theorem P10_6_of (h : CrossingTight) (g : ExpectedBandCounts)
    (k : SimultaneousAncestry) : P10_6 := S19.P10_6_of h g k
theorem L10_7_of (h : MarginalVolumeTransfer) (g : LocalPrimalJoins)
    (k : U10_7_degree) : L10_7 := S19.L10_7_of h g k

theorem D10_2_specializes (h : D10_2) : S19.D10_2 := fun p => ⟨diskRealization p,h p⟩
theorem L10_3_specializes (h : L10_3) : S19.L10_3 := by
  obtain ⟨J,hJ⟩ := h.2
  exact ⟨J,fun p => ⟨diskRealization p,h.1 p,hJ p⟩⟩
theorem L10_4_specializes (h : L10_4) : S19.L10_4 := by
  refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro p hp
  exact ⟨diskRealization p,h.1 p,h.2.2.2.2 p hp⟩

end CriticalFK.I01
