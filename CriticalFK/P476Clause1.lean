import CriticalFK.P476Regular
import CriticalFK.S44Bridge
import CriticalFK.S44StatementsTexts
import CriticalFK.S44StatementsMap

/-! P476: the regular critical readout, with the new geometry law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P476
open S04 S05 S07 P155 P230

def smp (r : ℝ) (w : S05.D × Fld dWin) : CutSample := S44.signedSample 0 (P166.mark r w.1, w.2)

theorem smp_swap {K : Set ℂ} {ds ds' : DiskState} {x : ℂ} {r : ℝ} {e : Fld dWin} (S : SwapS K ds ds') : ∃ y g, smp r ((ds, x), e) = (((ds, x), y), g) ∧ smp r ((ds', x), e) = (((ds', x), y), g) := by
  refine ⟨_, _, rfl, ?_⟩
  show (((ds', x), boundaryLabel ds'.2.2 x r), (S44.signedExploration 0 x (boundaryLabel ds'.2.2 x r) e).geometry) = _
  rw [S.bdy]; rfl

theorem readout_meas (h1 : S44.P5_3) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : AEMeasurable (cutReadout 2) (S44.cutLaw z) := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have h := h1 (z.1 + z.2) (z.1 / (z.1 + z.2)) hs (div_pos hz.1 hs) ((div_lt_one hs).2 (by linarith [hz.2]))
  have ez : ((z.1 + z.2) * (z.1 / (z.1 + z.2)), (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))) = z := by
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp
    ring
  simp only [ez] at h
  exact h.1.1

theorem disk_rule {ds : DiskState} {f : ℂ → ℂ} {c : DiskState} (hc : c = pulledDisk 2 ds f) (h : Conf f dWin dWin) :
    unitField 2 c = chg 2 dWin f (unitField 2 ds) := by rw [hc]; exact P104.unit_pulled 2 ds h

theorem clause1 (h1 : S44.P5_3) (h2 : S44.P5_7) (h3 : S44.CritMap_exists) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    (∀ᵐ p ∂S44.cutLaw z, BranchProxy (cutReadout 2 p)) ∧ ∀ t : ℝ≥0, ∀ᵐ p ∂S44.cutLaw z, PostProxy (cutReadout 2 p) t := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have pK := P166.K_prob P158.l44 hs
  have pG := P166.gff_prob 0
  have sF : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have sD : StandardBorelSpace S05.D := by
    have := P189.finite_standard (X := ℂ)
    have : StandardBorelSpace StripField := LQGMetric.standardBorelSpace_distOn _
    exact inferInstanceAs (StandardBorelSpace ((StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ))
  set r := z.1 / (z.1 + z.2)
  set μ := (S05.K 2 (z.1 + z.2)).prod (gffLaw dWin fun _ => (0 : ℝ)) with hμ
  have hC := h2.1 z hz 0
  have mM : Measurable (Prod.map (P166.mark r) (id : Fld dWin → Fld dWin)) := (P91.measurable_mark _).prodMap measurable_id
  have eS := P166.signed_eq z 0
  have mΦ : AEMeasurable (smp r) μ := by
    have := hC.2.2.1; rw [eS] at this
    exact this.comp_measurable mM
  have lΦ : μ.map (smp r) = S44.cutLaw z := by
    rw [← hC.2.2.2.1, eS]
    have := hC.2.2.1; rw [eS] at this
    exact (AEMeasurable.map_map_of_aemeasurable this mM.aemeasurable).symm
  have mR : AEMeasurable (fun w => cutReadout 2 (smp r w)) μ := by
    have := readout_meas h1 hz
    rw [← lΦ] at this; exact this.comp_aemeasurable mΦ
  have hA : ∀ᵐ w ∂μ, w ∈ {w | P112.Marks (smp r w).1 ∧ P100.Fair (smp r w).2 ∧ P230.Read (smp r w).1 (smp r w).2} := by
    have := ae_read h1 h3 hz
    rw [← lΦ] at this; exact ae_of_ae_map mΦ this
  have hT : ∀ᵐ w ∂μ, P103.Tame (smp r w).2 := hA.mono fun w h => h.2.1.1
  have a1 : ∀ n, ∀ᵐ w ∂μ, ∀ c : DiskState, (Conf (chC n (cutReadout 2 (smp r w))) dWin dWin →
      unitField 2 c = chg 2 dWin (chC n (cutReadout 2 (smp r w))) (unitField 2 w.1.1)) → ProxyChange w.1.1 c (chC n (cutReadout 2 (smp r w))) := fun n =>
    ae_rule hs (F := fun w => chC n (cutReadout 2 (smp r w))) (fun z _ => (meas_chC n z).comp_aemeasurable mR) (fun w => chC_or) hA
      fun K ds ds' x e hK S _ hc hKs => by
        obtain ⟨y, g, e1, e2⟩ := smp_swap (r := r) (x := x) (e := e) S
        simp only [e1] at hc hKs ⊢
        simp only [e2]
        rw [chC_swap hK S hc hKs]; exact fun _ _ => rfl
  have a2 : ∀ t, ∀ᵐ w ∂μ, ∀ c : DiskState, (Conf (poC t (cutReadout 2 (smp r w))) dWin dWin →
      unitField 2 c = chg 2 dWin (poC t (cutReadout 2 (smp r w))) (unitField 2 w.1.1)) → ProxyChange w.1.1 c (poC t (cutReadout 2 (smp r w))) := fun t =>
    ae_rule hs (F := fun w => poC t (cutReadout 2 (smp r w))) (fun z _ => (meas_poC t z).comp_aemeasurable mR) (fun w => poC_or t) hA
      fun K ds ds' x e hK S hA hc hKs => by
        obtain ⟨y, g, e1, e2⟩ := smp_swap (r := r) (x := x) (e := e) S
        simp only [mem_ofPred_eq, e1] at hA hc hKs ⊢
        simp only [e2]
        rw [poC_swap hA.1 hA.2.1.1 hK S hc hKs]; exact fun _ _ => rfl
  have a3 : ∀ n, ∀ᵐ w ∂μ, ∀ c : DiskState, (Conf (poC (chT n (cutReadout 2 (smp r w))) (cutReadout 2 (smp r w))) dWin dWin →
      unitField 2 c = chg 2 dWin (poC (chT n (cutReadout 2 (smp r w))) (cutReadout 2 (smp r w))) (unitField 2 w.1.1)) →
      ProxyChange w.1.1 c (poC (chT n (cutReadout 2 (smp r w))) (cutReadout 2 (smp r w))) := fun n =>
    ae_rule hs (F := fun w => poC (chT n (cutReadout 2 (smp r w))) (cutReadout 2 (smp r w)))
      (fun z hz => aemeasurable_of_tendsto_metrizable_ae atTop (fun k => (meas_poC_up (k + 1) n z).comp_aemeasurable mR)
        (hA.mono fun w hw => poC_right hw.1 hw.2.1 _ hz)) (fun w => poC_or _) hA
      fun K ds ds' x e hK S hA hc hKs => by
        obtain ⟨y, g, e1, e2⟩ := smp_swap (r := r) (x := x) (e := e) S
        simp only [mem_ofPred_eq, e1] at hA hc hKs ⊢
        simp only [e2]
        rw [poT_swap hA.1 hA.2.1 hA.2.2 hK S hc hKs]; exact fun _ _ => rfl
  -- the records
  have post : ∀ (w : S05.D × Fld dWin) (t : ℝ≥0) (p : Component S05.D), (cutReadout 2 (smp r w)).exploration.remaining t = some p →
      p.chart = poC t (cutReadout 2 (smp r w)) ∧ p.disk.1 = pulledDisk 2 w.1.1 p.chart := fun w t p hp => by
    classical
    refine ⟨by funext z; unfold poC; rw [hp]; rfl, ?_⟩
    change (if (t : ℝ≥0∞) < duration 2 (smp r w).1 (smp r w).2 then some (stateAt 2 (smp r w).1 (smp r w).2 _) else none) = some p at hp
    split_ifs at hp
    obtain rfl := Option.some.inj hp
    rfl
  refine ⟨?_, fun t => ?_⟩
  · rw [← lΦ]
    refine push mΦ (R := fun p => BranchProxy (cutReadout 2 p)) ?_ hT fun d g g' a b h => branch_same a b h
    filter_upwards [ae_all_iff.2 a1, ae_all_iff.2 a3] with w b1 b3 n ch hch
    have e1 : ch.chart = chC n (cutReadout 2 (smp r w)) := by funext z; unfold chC; rw [hch]; rfl
    have e2 : ch.time = chT n (cutReadout 2 (smp r w)) := by unfold chT; rw [hch]; rfl
    have e3 : ch.disk.1 = pulledDisk 2 w.1.1 ch.chart := by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 (smp r w).1 (smp r w).2 n).map (pinchChild 2 (smp r w).1 (smp r w).2) = some ch from hch)
      obtain ⟨-, rfl⟩ := raw_time hc
      rfl
    refine ⟨?_, fun p hp => ?_⟩
    · rw [e1]; exact b1 n _ fun h => disk_rule (e3.trans (by rw [e1])) h
    · rw [e2] at hp
      obtain ⟨q1, q2⟩ := post w _ p hp
      rw [q1]; exact b3 n _ fun h => disk_rule (q2.trans (by rw [q1])) h
  · rw [← lΦ]
    refine push mΦ (R := fun p => PostProxy (cutReadout 2 p) t) ?_ hT fun d g g' a b h => post_same a b h
    filter_upwards [a2 t] with w b2 p hp
    obtain ⟨q1, q2⟩ := post w _ p hp
    rw [q1]; exact b2 _ fun h => disk_rule (q2.trans (by rw [q1])) h


end CriticalFK.P476
