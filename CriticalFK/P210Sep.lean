import CriticalFK.P210Part
import CriticalFK.S10DefsSweep
import IGBlueprint.Lib.N6_4Retime
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_1Same

/-! P210 (Lemma 6.5): target separation, and meeting on the common prefix only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y y' : Sph} {p q : Curve} {s : Side} {a b : ℝ} {D : Set Sph}

theorem simple_part {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : (c.part u v).Simple := by
  rw [N4_5B.part_eq]; exact N4_5B.simple_ofRaw (N4_5B.partP_inj hc hu huv hv)

/-- Parts of simple curves with the same trace from the same start agree. -/
theorem part_eq_of (hp : p.Simple) (hq : q.Simple) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h0 : p.run 0 = q.run 0) (h1 : p.run u = q.run v)
    (h : p.run '' Icc 0 u = q.run '' Icc 0 v) : p.part 0 u = q.part 0 v := by
  have e1 : ∀ (c : Curve) (t : ℝ), (c.part 0 t).start = c.run 0 := fun c t => N1_1J.part_start c 0 t
  have e2 : ∀ (c : Curve) (t : ℝ), (c.part 0 t).finish = c.run t := fun c t => N1_1J.part_finish c 0 t
  rcases hu.1.eq_or_lt with e | hu0
  · have hv0 : v = 0 := by
      have h2 : q.run v = q.run 0 := by rw [← h1, ← e, h0]
      exact hq hv ⟨le_rfl, zero_le_one⟩ h2
    subst hv0 e
    show Curve.ofFun (fun s => p.run (0 + (0 - 0) * s)) = Curve.ofFun fun s => q.run (0 + (0 - 0) * s)
    congr 1
    funext t
    rw [show (0 : ℝ) + (0 - 0) * t = 0 by ring, h0]
  · have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e => hu0.ne' (hp hu ⟨le_rfl, zero_le_one⟩ (by rw [h1, ← e, h0]))
    refine N6_4.eq_of_trace (simple_part hp le_rfl hu0 hu.2) (simple_part hq le_rfl hv0 hv.2) ?_ ?_ ?_
    · rw [N15_1.trace_part p le_rfl hu.1 hu.2, N15_1.trace_part q le_rfl hv.1 hv.2, h]
    · rw [e1, e1, h0]
    · rw [e2, e2, h1]

theorem after_trace (hp : p.Simple) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (p.after (p.part 0 r)).trace = p.run '' Icc r 1 := by
  obtain ⟨t, ht, e, e'⟩ := Classical.epsilon_spec (p := fun c => ∃ t ∈ unitInterval, p.part 0 t = p.part 0 r ∧ p.part t 1 = c) ⟨_, r, hr, rfl, rfl⟩
  have h1 := congrArg Curve.trace e
  rw [N15_1.trace_part p le_rfl ht.1 ht.2, N15_1.trace_part p le_rfl hr.1 hr.2] at h1
  have h2 : t = r := by
    obtain ⟨u, hu, e2⟩ := (h1 ▸ ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩ : p.run t ∈ p.run '' Icc 0 r)
    obtain ⟨v, hv, e3⟩ := (h1.symm ▸ ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩ : p.run r ∈ p.run '' Icc 0 t)
    have h3 := hp ⟨hu.1, hu.2.trans hr.2⟩ ht e2
    have h4 := hp ⟨hv.1, hv.2.trans ht.2⟩ hr e3
    exact le_antisymm (h3 ▸ hu.2) (h4 ▸ hv.2)
  show (Classical.epsilon _ : Curve).trace = _
  rw [← e', N15_1.trace_part p ht.1 ht.2 le_rfl, h2]

theorem is_comp {A D : Set Sph} (hD : IsOpen D) (hc : IsConnected D) (hs : D ⊆ A) (hcl : closure D ∩ A ⊆ D) : IsComp A D := by
  obtain ⟨z, hz⟩ := hc.nonempty
  refine ⟨z, hs hz, Subset.antisymm (hc.isPreconnected.subset_connectedComponentIn hz hs) ?_⟩
  exact conn_sub isPreconnected_connectedComponentIn (fun w hw => ⟨D, hD, hw.2, inter_subset_left⟩)
    (fun w hw h => hcl ⟨h, connectedComponentIn_subset _ _ hw⟩) ⟨z, mem_connectedComponentIn (hs hz), hz⟩

/-- One side of the separation. -/
theorem sep_side (hP : Br Ω K V g x y p.run) (hQ : Br Ω K V g x y' q.run) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (hD : Pkt Ω K V g x y' q.run s a b D)
    (e : p.run '' Icc 0 r = q.run '' Icc 0 b) (hS : p.run '' Ioc r 1 ⊆ D ∪ Bas Ω g x s (q.run a) (q.run b)) :
    IsComp (Ω \ (p.part 0 r).trace) D ∧ (p.after (p.part 0 r)).trace ⊆ closure D ∧ ∃ u, p.run u ∈ D := by
  have ht : (p.part 0 r).trace = q.run '' Icc 0 b := by rw [N15_1.trace_part p le_rfl hr.1 hr.2.le, e]
  refine ⟨is_comp hD.opn hD.con (fun w hw => ⟨hD.sub hw, ?_⟩) ?_, ?_, ?_⟩
  · rw [ht]; rintro ⟨t, -, rfl⟩; exact hD.miss t hw
  · rintro w ⟨hw, hwΩ, hwn⟩
    rcases hD.cl hw with (h1 | h1) | ⟨t, ht', rfl⟩
    · exact h1
    · exact absurd hwΩ h1.2.1
    · exact absurd (ht ▸ ⟨t, ⟨hD.lo.le.trans ht'.1, ht'.2⟩, rfl⟩) hwn
  · rw [after_trace hP.inj ⟨hr.1, hr.2.le⟩, ← closure_Ioc hr.2.ne]
    exact (image_closure_subset_closure_image hP.cont).trans (closure_minimal (hS.trans (union_subset subset_closure hD.base)) isClosed_closure)
  · obtain ⟨u, hu, hin⟩ := hP.slim r 1 hr.1 hr.2 le_rfl
    exact ⟨u, (hS ⟨u, Ioo_subset_Ioc_self hu, rfl⟩).resolve_right fun h => h.2.1 hin⟩

/-- **Separation of the targets and meeting on the common prefix.** -/
theorem separation {U : Window} (hP : Br (onSphere U) K V g x y p.run) (hQ : Br (onSphere U) K V g x y' q.run) (hy : y ∉ q.trace) (hy' : y' ∉ p.trace) :
    S10.TargetSeparation U p q ∧ S10.MeetsOnlyOnCommonPrefix p q := by
  obtain ⟨r, hr, s, a, b, D, hD, e1, e2, h1, h2⟩ := split hP hQ fun u hu e => hy ⟨u, hu, e⟩
  obtain ⟨r', hr', s', a', b', D', hD', e1', e2', h1', h2'⟩ := split hQ hP fun u hu e => hy' ⟨u, hu, e⟩
  have hbI := hD.icc (t := b) ⟨hD.lt.le, le_rfl⟩
  have hb'I := hD'.icc (t := b') ⟨hD'.lt.le, le_rfl⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
  have hr'I : r' ∈ Icc (0 : ℝ) 1 := ⟨hr'.1, hr'.2.le⟩
  have f1 : b' ≤ r := not_lt.1 fun h => h1 b' ⟨h, hb'I.2⟩ ⟨r', hr'I, e1'⟩
  have f2 : b ≤ r' := not_lt.1 fun h => h1' b ⟨h, hbI.2⟩ ⟨r, hrI, e1⟩
  have f3 : r = b' := by
    obtain ⟨u, hu, e⟩ : p.run r ∈ p.run '' Icc 0 b' := by rw [← e2', e1]; exact ⟨b, ⟨hbI.1, f2⟩, rfl⟩
    exact le_antisymm (hP.inj ⟨hu.1, hu.2.trans hb'I.2⟩ hrI e ▸ hu.2) f1
  have h00 : p.run 0 = q.run 0 := hP.start.trans hQ.start.symm
  have f4 : r' = b := hQ.inj hr'I hbI (by rw [e1', ← f3, e1])
  have hpq : p.part 0 r = q.part 0 b := part_eq_of hP.inj hQ.inj hrI hbI h00 e1 e2
  constructor
  · obtain ⟨c1, c2, u, hu⟩ := sep_side hP hQ hr hD e2 h2
    obtain ⟨d1, d2, -⟩ := sep_side hQ hP hr' hD' e2' h2'
    rw [f4, ← hpq] at d1 d2
    refine ⟨p.part 0 r, ⟨r, hrI, rfl⟩, ⟨b, hbI, hpq.symm⟩, D, D', c1, d1, fun e => hD'.miss u (e ▸ hu), c2, d2⟩
  · rintro z ⟨⟨u, hu, rfl⟩, v, hv, e⟩
    have hur : u ≤ r := not_lt.1 fun h => h1 u ⟨h, hu.2⟩ ⟨v, hv, e⟩
    obtain ⟨v', hv', e3, e4⟩ := initial hP.cont hQ.cont hP.inj hQ.inj h00 hu
      ((image_mono (Icc_subset_Icc le_rfl hur)).trans (e2.subset.trans (image_mono (Icc_subset_Icc le_rfl hbI.2))))
    have key : ∀ {c : Curve} (_ : c.Simple) {t : ℝ} (_ : t ∈ Icc (0 : ℝ) 1), c.between c.start (c.run t) = c.part 0 t := fun {c} hc {t} ht => by
      show c.part (c.firstTime {c.start}) (c.firstTime {c.run t}) = _
      rw [show c.start = c.run 0 from rfl, N15_1.firstTime_run hc ⟨le_rfl, zero_le_one⟩, N15_1.firstTime_run hc ht]
    rw [key hP.inj hu, ← e3, key hQ.inj hv']
    exact part_eq_of hP.inj hQ.inj hu hv' h00 e3.symm e4

end CriticalFK.P210
