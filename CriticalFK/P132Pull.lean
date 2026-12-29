import CriticalFK.P131Data
import CriticalFK.P129Path
import CriticalFK.S06StatementsImages

/-! P132: the closed child map is conformal inside, and it carries the weighted networks of the child to
networks of the parent (U4.6 for one map: geometry first, then the re-embedding). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P132
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P131

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω] {γ p s : ℝ} {c : ChartCoupling E Ω}

/-- The chart of the disk by the strip. -/
def lg (z : ℂ) : ℂ := Complex.log (uncayley z)

theorem conf_lg : Conf lg dWin quantumStrip := P101.conf_strip

theorem compactify_lg {z : ℂ} (hz : z ∈ points dWin) : compactify (lg z) = z := by
  have h := conf_lg.maps hz
  have hu : uncayley z ≠ 0 := half_ne (P101.conf_uncayley.maps hz)
  rw [points_dWin, mem_ball_zero_iff] at hz
  have h1 : (1 : ℂ) - z ≠ 0 := fun e => by
    rw [← sub_eq_zero.1 e, norm_one] at hz; exact lt_irrefl _ hz
  have hI := Complex.I_ne_zero
  rw [compactify, lg, Complex.exp_log hu, S04.cayley, uncayley]
  have e1 : Complex.I * (1 + z) / (1 - z) - Complex.I = 2 * Complex.I * z / (1 - z) := by field_simp; ring
  have e2 : Complex.I * (1 + z) / (1 - z) + Complex.I = 2 * Complex.I / (1 - z) := by field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]
  field_simp

theorem confOnto_disk {a : ℂ → ℂ} (h : ConfOnto a quantumStrip quantumStrip) : ConfOnto (compactify ∘ a ∘ lg) dWin dWin := by
  have k := conf_compactify.comp (h.conf.comp conf_lg)
  refine ⟨k.diff, k.maps, k.inj, fun w hw => ?_⟩
  obtain ⟨z, hz, e⟩ := h.2.surjOn (conf_lg.maps hw)
  refine ⟨compactify z, conf_compactify.maps hz, ?_⟩
  show compactify (a (lg (compactify z))) = w
  rw [show lg (compactify z) = z from log_compactify hz, e, compactify_lg hw]

/-- **The pullback for a qualified embedding.** -/
theorem child_pull (h6 : U4_6_pullback_repaired) (Dp : Data γ p) (Ds : Data γ s) (Q : QualifiedEmbedding γ p s c) :
    ∀ᵐ ω ∂c.geometryLaw.prod c.fieldLaw, Conf (c.closedMap ω) dWin dWin ∧
      ∀ q : InteriorPath (points dWin), length (unitProxy γ (c.parent ω.2).1) (c.closedMap ω ∘ q.1) 0 1 =
        weightedLength (unitProxy γ (c.child ω).1) (fun z => ENNReal.ofReal (‖deriv (c.closedMap ω) z‖ ^ chargeWeight γ)) q.1 := by
  obtain ⟨g1, g2, mp, mc, -, lp, lc, cc, mcan, mre, hae⟩ := Q
  have mL : Measurable (chg γ dWin lg : StripField → S04.DiskField) := measurable_chg γ conf_lg
  have loc : ∀ {X : Type} [MeasurableSpace X] {P : Measure X} {f : X → DiskState} {l : ℝ}, Measurable f → P.map f = diskLaw γ l →
      Data γ l → LocGFF dWin (P.map fun x => chg γ dWin lg (f x).1) := fun {X} _ {P f l} mf e D => by
    have : P.map (fun x => chg γ dWin lg (f x).1) = ((P.map f).map Prod.fst).map (chg γ dWin lg) := by
      rw [Measure.map_map measurable_fst mf, Measure.map_map mL (measurable_fst.comp mf)]; rfl
    rw [this, e, D.fst]; exact S03S2.locGFF_chg γ conf_lg D.stripLoc
  have key := h6 c.geometryLaw c.fieldLaw dWin dWin γ (fun x => chg γ dWin lg (c.parent x).1)
    (fun _ e => c.canonical e ∘ lg) (fun _ ω => compactify ∘ c.reembed ω ∘ lg) (fun _ ω => chg γ dWin lg (c.child ω).1)
    (mL.comp (measurable_fst.comp mp)) (loc mp lp Dp) (fun _ e => (cc e).comp conf_lg)
    (fun _ => hae.mono fun ω h => confOnto_disk h.1)
    (fun _ => ⟨mL.comp (measurable_fst.comp mc), loc mc lc Ds⟩)
    (fun _ => by
      filter_upwards [hae] with ω h
      have k1 := (cc ω.1).comp h.1.conf
      show chg γ dWin lg (c.child ω).1 = chg γ dWin ((c.canonical ω.1 ∘ lg) ∘ (compactify ∘ c.reembed ω ∘ lg)) (chg γ dWin lg (c.parent ω.2).1)
      rw [h.2.2, chg_comp γ k1 conf_lg]
      refine S03S2.chg_congr' γ (fun z hz => ?_) _
      show c.canonical ω.1 (c.reembed ω (lg z)) = c.canonical ω.1 (lg (compactify (c.reembed ω (lg z))))
      rw [show lg (compactify (c.reembed ω (lg z))) = c.reembed ω (lg z) from log_compactify (h.1.conf.maps (conf_lg.maps hz))])
    (fun _ z => mcan (lg z)) (fun _ z => P91.measurable_compactify.comp (mre (lg z)))
  filter_upwards [key, hae] with ω k h
  have e : EqOn ((c.canonical ω.1 ∘ lg) ∘ (compactify ∘ c.reembed ω ∘ lg)) (c.closedMap ω) (points dWin) := fun z hz => by
    have hz' := conf_lg.maps hz
    show c.canonical ω.1 (lg (compactify (c.reembed ω (lg z)))) = c.closedMap ω z
    rw [show lg (compactify (c.reembed ω (lg z))) = c.reembed ω (lg z) from log_compactify (h.1.conf.maps hz'), ← h.2.1 _ hz', compactify_lg hz]
  have c1 := ((cc ω.1).comp conf_lg).comp (confOnto_disk h.1).conf
  refine ⟨⟨c1.diff.congr fun z hz => (e hz).symm, c1.inj.congr e, c1.maps.congr e⟩, fun q => ?_⟩
  have k3 := k 0 q
  refine (length_congr _ fun t ht => (e (q.2 t ht)).symm).trans (k3.trans (weightedLength_congr _ q fun z hz => ?_))
  rw [e.deriv dWin.isOpen hz]

/-- The common networks of the child give common networks of the parent. -/
theorem parent_network {h g : StripField} {F : C(ℂ, ℂ)} {A : Set ℂ} {T : ℝ≥0∞} (hF : Conf F dWin dWin)
    (hl : ∀ q : InteriorPath (points dWin), length (unitProxy γ h) (F ∘ q.1) 0 1 =
        weightedLength (unitProxy γ g) (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ)) q.1)
    (hT : ImageBound γ g A T) : NetworkBound (points dWin) (unitProxy γ h) (fun _ => 1) id (F '' A) T := by
  intro n a ha ε hε
  obtain ⟨v, hv, q, hq⟩ := hT F hF F.continuous.continuousOn n a ha ε hε
  refine ⟨F v, hF.maps hv, fun i => ⟨F.comp (q i).1, fun t ht => hF.maps ((q i).2 t ht)⟩, fun i => ⟨?_, (hq i).2.1, ?_⟩⟩
  · show F ((q i).1 0) = F v
    rw [(hq i).1]
  · refine le_trans (P129.weightedLength_le_length (M := 1) fun _ _ => le_rfl) ?_
    rw [one_mul]
    exact (hl (q i)).le.trans (hq i).2.2

end CriticalFK.P132
