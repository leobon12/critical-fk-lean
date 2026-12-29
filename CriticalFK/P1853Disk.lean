import CriticalFK.P1853Rim
import CriticalFK.P1863Size
import CriticalFK.P475Area
import CriticalFK.P192Length
import CriticalFK.P1853Tour

/-! P1853. **The disk of each caller of almost every exploration has its own area and length, read from its field** (`charts_good`,
`P1863.GoodCharts`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13 P1832
open S04 (DiskState diskState)
open S11 (ComparisonBase CallerMetadata)

/-- A Borel set of good disks, full for all reference disks of positive length. -/
theorem exists_diskSet : ∃ A : Set DiskState, MeasurableSet A ∧ (∀ d ∈ A, GoodRim (d.2.2 : Measure ℂ) → P1863.GoodDisk d) ∧
    ∀ s : ℝ, 0 < s → ∀ᵐ d ∂S04.criticalDisk s, d ∈ A := by
  obtain ⟨A, mA, a1, a2⟩ := P475.exists_arSet
  have ms : Measurable (diskState 2) := P101.measurable_diskState 2
  have mf : Measurable fun d : DiskState => MoT.Anc6.ofStrip 2 d.1 := (P91.measurable_ofStrip 2).comp measurable_fst
  have : StandardBorelSpace DiskState := inferInstance
  have me : MeasurableSet {d : DiskState | d = diskState 2 d.1} := measurableSet_eq_fun measurable_id (ms.comp measurable_fst)
  refine ⟨{d | d = diskState 2 d.1} ∩ ((fun d : DiskState => MoT.Anc6.ofStrip 2 d.1) ⁻¹' A) ∩ {d | P231.Intr d},
    (me.inter (mf mA)).inter P231.measurableSet_intr, ?_, fun s hs => ?_⟩
  · rintro d ⟨⟨h1,h2⟩,h3⟩ hr
    obtain ⟨g,p⟩ := (goodRim_iff d.2.2).1 hr
    refine ⟨h3,?_,h1,g,p⟩
    rw [h1]; exact (P475.arH_iff _).1 (a1 _ h2)
  · have hi := P231.ae_intr P158.l44 P192.intrinsic_version_closed hs
    have h1 := ae_of_ae_map (P88.measurable_halfSample 2 s).aemeasurable (a2 s hs)
    have hm := ms.comp (P110.measurable_field 2 s)
    have h2 : ∀ᵐ d ∂S04.criticalDisk s, d = diskState 2 d.1 ∧ MoT.Anc6.ofStrip 2 d.1 ∈ A :=
      (ae_map_iff hm.aemeasurable (me.inter (mf mA))).2 (h1.mono fun ω hω => ⟨rfl,hω⟩)
    filter_upwards [hi,h2] with d a b using ⟨b,a⟩

/-- **All disks are good.** -/
theorem disks_good {P : Measure ComparisonBase} {n : ℕ} (h : BirthMarginal P n) :
    ∀ᵐ b ∂P, S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1 → P1863.GoodDisk (b.quantum 0 n).disk := by
  have hr := rims_good h
  obtain ⟨A,mA,a1,a2⟩ := exists_diskSet
  obtain ⟨h1,-,h3,-⟩ := h
  have key : ∀ᵐ b ∂P, S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1 →
      0 < (S11.callerMetadata depth b 0 n).1 → (b.quantum 0 n).disk ∈ A := by
    refine ae_imp_of_ae_restrict (s := {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}) ?_
    have hq := P227.measurable_quantum 0 n
    have hp := h1.prodMk (P231.measurable_disk.comp hq).aemeasurable
    have mG : MeasurableSet {x : CallerMetadata × DiskState | 0 < x.1.1 → x.2 ∈ A} :=
      (measurableSet_lt measurable_const measurable_fst.fst).imp (measurable_snd mA)
    have hb : ∀ᵐ x ∂((P.restrict {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}).map
        fun b => S11.callerMetadata depth b 0 n).bind (fun m => (S04.criticalDisk m.1).map fun d => (m,d)), 0 < x.1.1 → x.2 ∈ A := by
      refine bind_ae P223.measurable_mixture.aemeasurable mG fun m => ?_
      refine (ae_map_iff measurable_prodMk_left.aemeasurable mG).2 ?_
      by_cases hm : 0 < m.1
      · exact (a2 _ hm).mono fun d hd _ => hd
      · exact ae_of_all _ fun d h => absurd h hm
    exact ae_of_ae_map hp (h3.ae_le hb)
  filter_upwards [hr,key] with b r k hn
  have g := r hn
  refine a1 _ (k hn ?_) g
  obtain ⟨-,p⟩ := (goodRim_iff (b.quantum 0 n).disk.2.2).1 g
  exact ENNReal.toReal_pos p.ne' (measure_ne_top _ _)

variable {Λ : Measure Input} [SFinite Λ] {q : Kernel Input Data}

theorem charts_good (h : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), P1863.GoodCharts r := by
  have := h.markov
  have h2 : (Λ ⊗ₘ q).map Prod.snd = Λ.bind q := Measure.snd_compProd Λ q
  have hd : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → P1863.GoodDisk (quantum r.2.1 n).disk := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := h.charts n
    rw [← h2, Measure.map_map alone_measurable measurable_snd] at h1
    exact ae_of_ae_map (alone_measurable.comp measurable_snd).aemeasurable (disks_good h1)
  filter_upwards [h.shown,hd] with r a b using ⟨a.real,a.charts,b⟩

end CriticalFK.P1853
#print axioms CriticalFK.P1853.charts_good
