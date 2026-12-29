import CriticalFK.P2124Fan
import CriticalFK.P1291Law
import CriticalFK.P964Limit
import CriticalFK.P1825Defs
import CriticalFK.P593Facts
import CriticalFK.P1880Fan

/-! P2124: the nodes of the primary limit tree are `Clean` (route of `P1880.transfer`). -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open S48 S08 I01 P1153 P1311

theorem length_pos : ∀ᵐ r ∂mixedLength, 0 ≤ r := by
  unfold mixedLength S09.normalizedFinite
  refine Measure.ae_smul_measure ?_ _
  rw [ae_withDensity_iff (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)]
  refine ae_of_all _ fun r h => ?_
  by_contra hr
  exact h (ite_eq_right fun h => hr h.le)

theorem clean_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) 
    {Ω' : Type} [MeasurableSpace Ω'] {p : PrimaryData Ω'} (hpm : IsMarkedPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → Clean v := by
  replace h3 := P660.Placement_of h3
  have hp := hpm.1
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ :=
    h3 Ω Z T Φ h h0 p.scale (fun j => (hp.2.1 j).1) hp.1
  let R : P661.Raw Z Y := ⟨law, p.scale ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have hFr : ∀ᵐ z ∂Φ.law, ∀ a, P908.Free (Φ.rim z a) (Φ.path z a) :=
    ae_all_iff.2 (P908.free_ae h ((P908.typical_ae h).mono fun z hz => hz.2.1))
  have good : ∀ᵐ y ∂law, ∀ s, (P661.GoodSide Φ ((R.q y).2.2 s) ∧ ∀ a, P660.GoodStep T (Φ.node ((R.q y).2.2 s) a)) ∧ P661.Nice Φ ((R.q y).2.2 s) ∧ ∀ a, P908.Free (Φ.rim ((R.q y).2.2 s) a) (Φ.path ((R.q y).2.2 s) a) := by
    have h1 : ∀ᵐ q ∂(law.map R.q), ∀ s, (P661.GoodSide Φ (q.2.2 s) ∧ ∀ a, P660.GoodStep T (Φ.node (q.2.2 s) a)) ∧ P661.Nice Φ (q.2.2 s) ∧ ∀ a, P908.Free (Φ.rim (q.2.2 s) a) (Φ.path (q.2.2 s) a) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae ((P661.side_good P661.fanNodes h).and ((P661.nice_ae h).and hFr))))
    exact ae_of_ae_map hq.aemeasurable h1
  have hr0 : ∀ᵐ y ∂law, 0 ≤ (R.q y).2.1 := by
    have h1 : ∀ᵐ q ∂(law.map R.q), 0 ≤ q.2.1 := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae length_pos)
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hp.1.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, good] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2 s).1.1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hver := P661.tree_version hN
  have hfree : ∀ᵐ y ∂law, R.tree Φ y ∈ {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Clean v} := by
    filter_upwards [good, hver, hr0] with y h2 h3 h4 A v hv
    obtain rfl := Sum.inr.inj ((h3 A).symm.trans hv)
    exact fan_clean h0 (h2 _).1.1 (h2 _).1.2 (h2 _).2.1 (h2 _).2.2 _ h4 _ _
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have mR : Measurable (R.tree Φ) := P661.tree_measurable hN
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = law.map (R.tree Φ) := by
    refine P1311.same_limit (f := fun j => p.finite (s j)) (g := x) (F := fun j x => finitePrimary x (p.scale (s j)) (pairAreaUnit (p.scale (s j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (a2 j).1) (fun j => (hp.2.1 _).2.2.trans (a2 j).2.symm) (fun j => hfin _)
      mp.aemeasurable mR.aemeasurable ?_ ?_
    · filter_upwards [P872.labels_of_marked hpm] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp hs.tendsto_atTop
    · filter_upwards [hc, hver] with y h1 h2
      exact tendsto_pi_nhds.2 fun a => by rw [h2 a]; exact h1 a
  have hfin' := P662.ae_map_of_null mR (clean_null _) hfree
  rw [← hlaw] at hfin'
  exact ae_of_ae_map mp.aemeasurable hfin'

end CriticalFK.P2124
