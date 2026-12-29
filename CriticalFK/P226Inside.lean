import CriticalFK.P226Patch
import CriticalFK.S11DefsPathData
import CriticalFK.S10ChecksChart
import CriticalFK.S10Checks
import IGBlueprint.Lib.N27_5TravelFixed

/-!
# P226: the charts and the fields of two random callers

`Gd a`: the almost sure properties of a path datum. `gd_cht`: its half-plane chart is a `Cht` onto its region. `half a h`: the half-plane
field of the caller. `sameFld_inside`: callers which are the same inside `V` have the same half-plane fields over `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N59_1Fin (H_sub)
open QuantumZipper (Hbar)
open CriticalFK.S11 (PathData QuantumChart)

/-- The almost sure properties of a path datum. -/
structure Gd (a : PathData) : Prop where
  unif : IsUniformization a.1.sphereMap disc a.region
  inj : InjOn a.1.embed (closure IGBlueprint.D)
  x1 : ‖a.2.2.1‖ = 1
  y1 : ‖a.2.2.2‖ = 1
  ne : a.2.2.1 ≠ a.2.2.2

/-- The chord chart of the disk between the two ends. -/
def cd (a : PathData) : SphereMap := S10.discChord a.2.2.1 a.2.2.2

def fa (a : PathData) : SphereMap := a.1.sphereMap ∘ cd a

/-- The half-plane field of the caller, centred by its mean. -/
def rd (a : PathData) (h : Fld dWin) : HField := pullAdd hWin (localCoord (cd a)) (fun _ => -(a.2.1 * S10.heightGap)) h

variable {a b : PathData}

theorem Gd.chart (h : Gd a) : a.chart = fa a := by
  unfold PathData.chart fa cd
  rw [S10.chordChart_disc h.x1 h.y1]

theorem Gd.strip (h : Gd a) : StripChart (cd a) disc (pt a.2.2.1) (pt a.2.2.2) :=
  ⟨S10.Chord.discChord_chart h.x1 h.y1 h.ne, (S10.Chord.injective_discChord h.x1 h.y1 h.ne).injOn⟩

theorem Gd.conf (h : Gd a) : IsConformalBijection (localCoord (cd a)) H IGBlueprint.D := by
  have h1 := h.strip.1.1.1
  exact Hydro.isConformalBijection_localCoord (E := IGBlueprint.D) h1

/-- The points of the chart in the closed disk. -/
theorem Gd.closed (h : Gd a) {z : Sph} (hz : z ∈ closure half) : ∃ w ∈ closure IGBlueprint.D, cd a z = pt w := by
  have h1 : cd a z ∈ closure disc := (N38_1Fin.frontier_strip h.strip).2.1 ▸ mem_image_of_mem (cd a) hz
  rw [N78Ray.closure_disc] at h1
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨w, by rw [show IGBlueprint.D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]; exact hw, e.symm⟩

theorem Gd.cht (h : Gd a) : Cht (fa a) a.region := by
  have hs := h.strip
  obtain ⟨⟨⟨r1, r2, r3, r4, r5⟩, r6⟩, -, -⟩ := hs.1
  have cS : ContinuousOn a.1.sphereMap (closure disc) := by
    intro x hx
    have hx' : x ≠ pole := by
      rw [N78Ray.closure_disc] at hx
      obtain ⟨w, -, e⟩ := hx
      rw [← e]; exact OnePoint.coe_ne_infty w
    exact (a.1.continuous_embed.continuousAt.comp (WindSwap.continuousAt_value hx')).continuousWithinAt
  have m : MapsTo (cd a) (closure half) (closure disc) := fun z hz => (N38_1Fin.frontier_strip hs).2.1 ▸ mem_image_of_mem (cd a) hz
  have cc : ContinuousOn (fa a) (closure half) := cS.comp r6 m
  refine ⟨⟨r1, h.unif.2.1, h.unif.2.2.1.comp r3, cc.mono subset_closure, fun z hz hne => ?_⟩, cc, ?_⟩
  · have hzH : z ∈ H := pt_half.1 hz
    obtain ⟨w, hw, e⟩ := r3.mapsTo hz
    have e' : localCoord (cd a) z = w := by show value (cd a (pt z)) = w; rw [← e]; rfl
    have d1 : DifferentiableAt ℂ (localCoord (cd a)) z := r5 z hz (by rw [← e]; exact OnePoint.coe_ne_infty w)
    have d2 : DifferentiableAt ℂ (localCoord a.1.sphereMap) (localCoord (cd a) z) := by
      rw [e']
      refine h.unif.2.2.2.2 w ⟨w, hw, rfl⟩ ?_
      show a.1.sphereMap (pt w) ≠ pole
      rw [show pt w = cd a (pt z) from e]; exact hne
    exact (d2.comp z d1).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  · intro z hz z' hz' he
    obtain ⟨w, hw, e⟩ := h.closed hz
    obtain ⟨w', hw', e'⟩ := h.closed hz'
    have he' : a.1.sphereMap (cd a z) = a.1.sphereMap (cd a z') := he
    rw [e, e'] at he'
    have h1 : w = w' := h.inj hw hw' he'
    exact hs.2 hz hz' (by rw [e, e', h1])

theorem two_inside {V : Window} (ha : Gd a) (hb : Gd b) (h : a.region ∩ onSphere V = b.region ∩ onSphere V) :
    Two (fa a) (fa b) a.region b.region (onSphere V) :=
  ⟨ha.cht, hb.cht, OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen, by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e, h⟩

/-- A `PullAdd` in a conformal chart is the chosen one. -/
theorem eq_pull {U W : Window} {f : ℂ → ℂ} {g : ℂ → ℝ} {h : Fld U} {k : Fld W} (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W))
    (hm : MapsTo f (points W) (points U)) (hg : ContinuousOn g (points W)) (hk : PullAdd f g h k) : k = pullAdd W f g h := by
  obtain ⟨P, p1, p2, -, p4⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hg
  exact N4_1.pullAdd_unique (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hd hi hz) hk
    fun φ => ⟨P φ, p1 φ, p4 φ, p2 h φ⟩

theorem sameFld_inside {V : Window} (ha : Gd a) (hb : Gd b) {h k : Fld dWin} (hs : S11.SameInside V a b h k) :
    SameFld (fa a) (fa b) (onSphere V) (rd a h) (rd b k) := by
  obtain ⟨hR, hP⟩ := hs
  have T := two_inside ha hb hR
  have ca := ha.conf
  have cb := hb.conf
  have pD : points dWin = IGBlueprint.D := S10.points_dWin
  set f : ℂ → ℂ := b.1.inverse ∘ a.1.embed with hf
  set W₀ : Window := win (IGBlueprint.D ∩ a.1.embed ⁻¹' onSphere V) with hW₀
  have pW : points W₀ = IGBlueprint.D ∩ a.1.embed ⁻¹' onSphere V := by
    show interior _ = _
    exact (Metric.isOpen_ball.inter (T.op.preimage a.1.continuous_embed)).interior_eq
  -- the change of the charts, read in the disks
  have key : ∀ z ∈ H, fa a (pt z) ∈ onSphere V → f (localCoord (cd a) z) = localCoord (cd b) (ch (fa a) (fa b) z) := fun z hz hV => by
    have h1 : fa b (pt (ch (fa a) (fa b) z)) = fa a (pt z) := by
      rw [(T.ch_spec (H_sub hz) hV (T.ne_pole hz hV)).1]
      exact (T.spec (N27_4Fin.pt_bar (H_sub hz)) hV).2
    have h2 : a.1.embed (localCoord (cd a) z) = b.1.embed (localCoord (cd b) (ch (fa a) (fa b) z)) := h1.symm
    show b.1.inverse (a.1.embed (localCoord (cd a) z)) = _
    rw [h2]
    exact b.1.inverse_embed hb.inj (subset_closure (cb.2.mapsTo (T.ch_up hz hV)))
  set I : ℂ → ℂ := Function.invFunOn (localCoord (cd a)) H with hI
  have cI : IsConformalBijection I IGBlueprint.D H := InteractingSLE.isConformalBijection_invFunOn IGBlueprint.Lib.N59_2Fin.isOpen_uh ca
  have hAI : ∀ w ∈ IGBlueprint.D, I w ∈ H ∧ localCoord (cd a) (I w) = w := fun w hw =>
    ⟨cI.2.mapsTo hw, Function.invFunOn_eq (ca.2.surjOn hw)⟩
  have hIV : ∀ w ∈ points W₀, I w ∈ {z : ℂ | z ∈ H ∧ fa a (pt z) ∈ onSphere V} := fun w hw => by
    rw [pW] at hw
    refine ⟨(hAI w hw.1).1, ?_⟩
    show a.1.embed (localCoord (cd a) (I w)) ∈ _
    rw [(hAI w hw.1).2]; exact hw.2
  have hsub : points W₀ ⊆ IGBlueprint.D := by rw [pW]; exact inter_subset_left
  have eqf : EqOn f (localCoord (cd b) ∘ ch (fa a) (fa b) ∘ I) (points W₀) := fun w hw => by
    have h1 := hIV w hw
    show f w = localCoord (cd b) (ch (fa a) (fa b) (I w))
    rw [← key _ h1.1 h1.2, (hAI w (hsub hw)).2]
  have hup : MapsTo (ch (fa a) (fa b) ∘ I) (points W₀) H := fun w hw => T.ch_up (hIV w hw).1 (hIV w hw).2
  have df : DifferentiableOn ℂ f (points W₀) :=
    (cb.1.comp (T.ch_diff.comp (cI.1.mono hsub) hIV) hup).congr eqf
  have jf : InjOn f (points W₀) := (cb.2.injOn.comp (T.ch_inj.comp (cI.2.injOn.mono hsub) hIV) hup).congr eqf.symm
  have mf : MapsTo f (points W₀) (points dWin) := fun w hw => by
    rw [eqf hw, pD]; exact cb.2.mapsTo (hup hw)
  have e0 := eq_pull (U := dWin) (W := W₀) df jf mf continuousOn_const hP
  intro W hW hWV
  have hsW : points W ⊆ {z : ℂ | z ∈ H ∧ fa a (pt z) ∈ onSphere V} := fun z hz => ⟨hW hz, hWV z hz⟩
  have mA : MapsTo (localCoord (cd a)) (points W) (points W₀) := fun z hz => by
    rw [pW]; exact ⟨ca.2.mapsTo (hW hz), hWV z hz⟩
  have hle : W₀ ≤ dWin := fun w hw => by
    show w ∈ points dWin
    rw [pD]; exact hsub hw
  have cc : ∀ c : ℝ, ContinuousOn (fun _ : ℂ => c) (points W) := fun c => continuousOn_const
  rw [← N21_2.pullAdd_id_restrict (U := hWin) (V := W) (fun z hz => hW hz)]
  unfold rd
  rw [N4_6FieldCompose.pullAdd_comp (U := dWin) (V := hWin) ca.1 ca.2.injOn (fun z hz => pD ▸ ca.2.mapsTo hz) continuousOn_const
      differentiableOn_id (injOn_id _) (fun z hz => hW hz) (cc 0),
    N4_6FieldCompose.pullAdd_comp (U := dWin) (V := hWin) cb.1 cb.2.injOn (fun z hz => pD ▸ cb.2.mapsTo hz) continuousOn_const
      (T.ch_diff.mono hsW) (T.ch_inj.mono hsW) (fun z hz => T.ch_up (hW hz) (hWV z hz)) (cc 0)]
  simp only [Function.comp_id, add_zero]
  rw [← N27_5.pullAdd_restrict_left (U := dWin) (V := W₀) hle (ca.1.mono fun z hz => hW hz) (ca.2.injOn.mono fun z hz => hW hz) mA (cc _), e0,
    N4_6FieldCompose.pullAdd_comp (U := dWin) (V := W₀) df jf mf continuousOn_const (ca.1.mono fun z hz => hW hz)
      (ca.2.injOn.mono fun z hz => hW hz) mA (cc _)]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => key z (hW hz) (hWV z hz)) fun z _ => ?_
  ring

end CriticalFK.P226
