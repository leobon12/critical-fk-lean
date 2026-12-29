import CriticalFK.P208Pairs
import CriticalFK.P208Levels
import CriticalFK.P208Traces

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem sameWall_directedOn {W V : Wall} (h : SameWall W V) (a : Curve) :
    S10.DirectedOn W a ↔ S10.DirectedOn V a := by
  simp only [S10.DirectedOn, sameWall_sideChart h]

theorem sameWall_complementaryArm {W V : Wall} (h : SameWall W V) (a : Curve) :
    complementaryArm W a = complementaryArm V a := by
  unfold complementaryArm
  congr 1
  funext b
  simp only [sameWall_directedOn h, h.1]

theorem sameWall_valid_iff {W V : Wall} (h : SameWall W V) : W.Valid ↔ V.Valid :=
  ⟨sameWall_valid h, sameWall_valid (sameWall_symm h)⟩

theorem sameWall_validPair {W V : Wall} (h : SameWall W V)
    (a : ArcData) (c d : ℝ) (s : Side) :
    ValidPair (W, a, c) s ↔ ValidPair (V, a, d) s := by
  simp only [ValidPair, PairDisjoint, sameWall_valid_iff h, sameWall_side h, h.1]

theorem sameWall_firstContact (J : AuxiliaryField) {W W' V V' : Wall}
    (hW : SameWall W W') (hV : SameWall V V') (a : ArcData) (s : Side) :
    FirstContact (J, W, V, a) s ↔ FirstContact (J, W', V', a) s := by
  simp only [FirstContact, DoubleSample.arm, DoubleSample.inner, DoubleSample.outer,
    DoubleSample.observed, sameWall_complementaryArm hV, hW.1, sameWall_side hW]

theorem sameWall_doubleLevel (J : AuxiliaryField) {W W' V V' : Wall}
    (hW : SameWall W W') (hV : SameWall V V') (a : ArcData) :
    DoubleSample.level (J, W, V, a) = DoubleSample.level (J, W', V', a) := by
  simp only [DoubleSample.level, DoubleSample.lift, DoubleSample.inner,
    DoubleSample.outer, sameWall_liftAtWall hW, sameWall_actualLevel hV]

/-- Both inclusive barriers in L6.4 apply simultaneously to all selected
walls and all counted directed components, in the outer wall's real lift. -/
theorem selected_contact_interval_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hl : S10.L6_2) (h4 : S10.L6_4) (p q : Bool) (B : Window)
    (hB : CoordinateBall B) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W V, Occurs (walls p J) W → Occurs (walls q J) V →
      ∀ a : ArcData, ProperArc B V a.arc → a.level = V.level →
        ∀ s, ValidPair (initialRecord (J, W, V, a)) s →
          FirstContact (J, W, V, a) s →
            actualLevel (liftAtWall J W) V - heightGap < W.datum s ∧
              W.datum s < actualLevel (liftAtWall J W) V + heightGap := by
  apply ae_doubleLaw_all_of hb hh hl p q B hB
    (fun J W V a => ∀ s, ValidPair (initialRecord (J, W, V, a)) s →
      FirstContact (J, W, V, a) s →
        actualLevel (liftAtWall J W) V - heightGap < W.datum s ∧
          W.datum s < actualLevel (liftAtWall J W) V + heightGap)
  · intro J W W' V V' a hW hV
    simp only [initialRecord, DoubleSample.outer, DoubleSample.observed,
      sameWall_validPair hW a (DoubleSample.level (J, W, V, a))
        (DoubleSample.level (J, W', V', a)),
      sameWall_firstContact J hW hV, sameWall_liftAtWall hW,
      sameWall_actualLevel hV, sameWall_datum hW]
  · simpa only [DoubleSample.level, DoubleSample.lift, DoubleSample.outer,
      DoubleSample.inner, DoubleSample.observed] using
      P207.L6_4_iff_contact_interval.mp h4 p q B hB

/-- Every counted first contact has exactly the side datum in the retained lift. -/
theorem selected_contact_level_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hl : S10.L6_2) (h4 : S10.L6_4) (p q : Bool) (B : Window)
    (hB : CoordinateBall B) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W V, Occurs (walls p J) W → Occurs (walls q J) V →
      ∀ a : ArcData, ProperArc B V a.arc → a.level = V.level →
        ∀ s, ValidPair (initialRecord (J, W, V, a)) s →
          FirstContact (J, W, V, a) s →
            actualLevel (liftAtWall J W) V = W.datum s := by
  filter_upwards [selected_contact_interval_of hb hh hl h4 p q B hB,
    selected_actualLevel_of hb hh p q] with J hc ha
  intro W V hW hV a hproper hlevel s hvalid hcontact
  obtain ⟨hlo, hhi⟩ := hc W V hW hV a hproper hlevel s hvalid hcontact
  exact actualLevel_eq_datum_of_interval (ha W V hW hV) s hlo hhi

/-- In one parity even a counted touching, without a crossing, is excluded. -/
theorem selected_sameParity_noContact_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hl : S10.L6_2) (h4 : S10.L6_4) (p : Bool) (B : Window)
    (hB : CoordinateBall B) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W V, Occurs (walls p J) W → Occurs (walls p J) V →
      ∀ a : ArcData, ProperArc B V a.arc → a.level = V.level →
        ∀ s, ValidPair (initialRecord (J, W, V, a)) s → ¬ FirstContact (J, W, V, a) s := by
  filter_upwards [selected_contact_level_of hb hh hl h4 p p B hB,
    selected_actualLevel_of hb hh p p, (hh p).1.2.2] with J hc ha hv
  intro W V hW hV a hproper hlevel s hvalid hcontact
  exact sameParity_actualLevel_ne_datum (hv.1 V hV).2.1 (hv.1 W hW).2.1
    (ha W V hW hV) s (hc W V hW hV a hproper hlevel s hvalid hcontact)

end CriticalFK.P208
