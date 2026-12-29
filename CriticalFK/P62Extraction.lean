import CriticalFK.P62LogTime
import CriticalFK.P62SelectorBasic
import LQGMetric.Papers.DFGPS.T12P2D
import MoT.S03A8B
import MoT.S03A9AD

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 S31 MoT.S03A2

theorem inMeasure_pullback {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Z : Ω → X} (hZ : AEMeasurable Z P)
    {f : ℕ → X → ℝ} {g : X → ℝ} (H : TendstoInMeasure (P.map Z) f atTop g) :
    TendstoInMeasure P (fun n ω => f n (Z ω)) atTop (fun ω => g (Z ω)) := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H ε hε)
    (fun _ => zero_le) (fun n => Measure.le_map_apply hZ {x | ε ≤ edist (f n x) (g x)})

theorem disk_probability (z : ℂ) (r : ℝ) : IsProbabilityMeasure (diskLaw z r) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
    (m := fun _ => 0) locallyIntegrableOn_zero

theorem disk_area_good (z : ℂ) (r : ℝ) :
    ∀ᵐ h ∂diskLaw z r, ∀ k, MoT.S03A2.AreaGood (nearParameter k) h := by
  apply ae_all_iff.2
  intro k
  have hloc : MoT.Anc.LocGFF (diskWindow z r) (diskLaw z r) := by
    have H := MoT.S03A9A.loc_gff
      (Lib.N25_2.gff_gffLaw (U := diskWindow z r)
        (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
        (m := fun _ => 0) locallyIntegrableOn_zero)
    change MoT.Anc.LocGFF (diskWindow z r) ((diskLaw z r).map id) at H
    rwa [Measure.map_id] at H
  filter_upwards [area_class (nearParameter_mem k) _ _ hloc] with h hh
  exact hh.self

theorem plane_area_good :
    ∀ᵐ h ∂wholePlaneLaw, ∀ k, MoT.S03A2.AreaGood (nearParameter k) h := by
  apply ae_all_iff.2
  intro k
  filter_upwards [MoT.S03A2.area_class (nearParameter_mem k) ⊤
    MoT.S03A8.freeLaw MoT.S03A8.freeLaw_loc] with h hh
  exact hh.self

/-- A countable collection of disk fields admits one common almost-sure subsequence. -/
theorem disk_family_subsequence (hE : S31.E1_Existence)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ι : Type} [Countable ι] (z : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (Z : ∀ i, Ω → Fld (diskWindow (z i) (r i)))
    (hZ : ∀ i, Measurable (Z i)) (hLaw : ∀ i, P.map (Z i) = diskLaw (z i) (r i))
    (a : ℕ → ℕ) (ha : StrictMono a) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ ω ∂P, ∀ i,
      ChaosSequenceLimit (a ∘ b) (Z i ω) (diskChaos (z i) (r i) (Z i ω)) := by
  choose F hFc hFt hF using fun i => QLE.Xa.exists_family (diskWindow (z i) (r i)).isOpen
  letI (i : ι) : Countable (F i) := (hFc i).to_subtype
  let J := Σ i, F i
  let f : J → ℕ → Ω → ℝ := fun j n ω =>
    ∫ x, j.2.val x ∂normalizedChaos (nearParameter (a n)) (Z j.1 ω)
  let g : J → Ω → ℝ := fun j ω => ∫ x, j.2.val x ∂diskChaos (z j.1) (r j.1) (Z j.1 ω)
  have hfg : ∀ j, TendstoInMeasure P (f j) atTop (g j) := by
    intro j
    have ht := hFt j.1 j.2.val j.2.property
    have H := (signed_near hE (hr j.1) ⟨j.2.val, ht.1⟩ ⟨ht.2.1, ht.2.2⟩).2.2
    have HH := H.comp (nearParameter_tendsto.comp ha.tendsto_atTop)
    rw [← hLaw j.1] at HH
    exact inMeasure_pullback (f := fun n h => ∫ x, j.2.val x ∂normalizedChaos
      (nearParameter (a n)) h)
      (g := fun h => ∫ x, j.2.val x ∂diskChaos (z j.1) (r j.1) h)
      (hZ j.1).aemeasurable HH
  obtain ⟨b, hb, hconv⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all hfg
  have hloc : ∀ i, ∀ᵐ ω ∂P, LocalMeasure (diskWindow (z i) (r i))
      (diskChaos (z i) (r i) (Z i ω)) := by
    intro i
    apply ae_of_ae_map (μ := P) (p := fun h => LocalMeasure (diskWindow (z i) (r i))
      (diskChaos (z i) (r i) h)) (hZ i).aemeasurable
    rw [hLaw i]
    exact (diskCandidate_of hE (z i) (r i) (hr i)).2.1
  refine ⟨b, hb, ?_⟩
  filter_upwards [hconv, ae_all_iff.2 hloc] with ω hω hl i
  apply (chaos_vg_iff _ _ _).2
  apply hF i _ _ (normalized_locFin _ _) (hl i).1
    (fun K hKU hK => (hl i).2 K hK hKU)
  intro φ hφ
  exact hω ⟨i, ⟨φ, hφ⟩⟩

theorem disk_subsequence (hE : S31.E1_Existence) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (a : ℕ → ℕ) (ha : StrictMono a) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ h ∂diskLaw z r,
      ChaosSequenceLimit (a ∘ b) h (diskChaos z r h) := by
  letI := disk_probability z r
  obtain ⟨b, hb, hlim⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => z) (fun _ => r) (fun _ => hr) (fun _ => id)
    (fun _ => measurable_id) (fun _ => Measure.map_id) a ha
  exact ⟨b, hb, hlim.mono fun h hh => hh ()⟩

theorem plane_disk_split (z : ℂ) (r : ℝ) :
    ∃ Z : Fld ⊤ → Fld (diskWindow z r), Measurable Z ∧ wholePlaneLaw.map Z = diskLaw z r ∧
      ∀ᵐ h ∂wholePlaneLaw, ∃ w : ℂ → ℝ, ContinuousOn w (points (diskWindow z r)) ∧
        restrictField (diskWindow z r) h = Z h + regular (diskWindow z r) w := by
  obtain ⟨Z, hZ, -, hw⟩ := MoT.S03A8.cell_split MoT.S03A8.freeLaw_free
    (ι := Unit) (fun _ => z) (fun _ => r)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  exact ⟨Z (), (hZ ()).measurable,
    Lib.N25_2.map_eq_gffLaw_zero
      (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (hZ ()), hw ()⟩

end CriticalFK.P62
