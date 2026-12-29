import CriticalFK.P227ReadLocal
import CriticalFK.P227Signs
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N78_MemberStraight
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N9_3FinBetween

/-! The readouts of a caller's fan are locally constant in an exterior target.
The fan is given in the disk and moved by the chart F of the caller. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

/-- A chart of a caller: continuous and injective on the closed disk, with an
open image of the open disk. -/
structure CallerMap (F : SphereMap) : Prop where
  cont : ContinuousOn F (closure disc)
  inj : InjOn F (closure disc)
  isOpen : IsOpen (F '' disc)

/-- A fan in the closed disk from x to the targets y. -/
structure DiskFan (x : ℂ) (y : ℕ → ℂ) (p : ℕ → Curve) : Prop where
  facts : FanFacts p
  source : ‖x‖ = 1
  target : ∀ i, ‖y i‖ = 1
  ne : ∀ i, x ≠ y i
  start : ∀ i, (p i).start = pt x
  finish : ∀ i, (p i).finish = pt (y i)
  inside : ∀ i, (p i).trace ⊆ closure disc

theorem compact_cdisc : IsCompact (closure (disc : Set Sph)) := isClosed_closure.isCompact

theorem DiskFan.nontrivial {x : ℂ} {y : ℕ → ℂ} {p : ℕ → Curve} (h : DiskFan x y p) (i : ℕ) :
    ¬ (p i).trace.Subsingleton := fun hs =>
  h.ne i (OnePoint.coe_injective ((h.start i).symm.trans ((hs
    (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
    (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)).trans (h.finish i))))

/-- A common prefix in the disk is one in the image. -/
theorem shared_map {F : SphereMap} (hF : CallerMap F) {c d : Curve} (hc : c.trace ⊆ closure disc)
    (hd : d.trace ⊆ closure disc) (hcn : ¬ c.trace.Subsingleton) (hdn : ¬ d.trace.Subsingleton)
    {r q : ℝ} (h : Shared c d r q) :
    ∃ r' q', Shared (c.map F) (d.map F) r' q' ∧
      ((c.map F).part 0 r').trace = F '' (c.part 0 r).trace := by
  obtain ⟨-, -, -, -, -, -, h1⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc hc hF.cont hF.inj hcn
  obtain ⟨-, -, -, -, -, -, h2⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc hd hF.cont hF.inj hdn
  obtain ⟨a, ha⟩ : ∃ a : unitInterval, (c.part 0 r).map F = (c.map F).part 0 a :=
    ⟨_, h1 ⟨r, h.hr⟩⟩
  obtain ⟨b, hb⟩ : ∃ b : unitInterval, (d.part 0 q).map F = (d.map F).part 0 b :=
    ⟨_, h2 ⟨q, h.hq⟩⟩
  refine ⟨a, b, ⟨N9_3Fin.simple_map' compact_cdisc h.left hc hF.cont hF.inj,
    N9_3Fin.simple_map' compact_cdisc h.right hd hF.cont hF.inj, a.2, b.2, ?_⟩, ?_⟩
  · rw [← ha, h.eq, hb]
  · rw [← ha]
    exact N4_1.trace_map_compact compact_cdisc
      ((prefix_trace_subset ⟨r, h.hr, rfl⟩).trans hc) hF.cont

/-- The last of finitely many points on a curve, as a time before the end. -/
theorem last_mark {c : Curve} (M : List Sph) (hM : c.finish ∉ M) :
    ∃ r ∈ unitInterval, r < 1 ∧ (r = 0 ∨ c.run r ∈ M) ∧
      ∀ m ∈ M, m ∈ c.trace → m ∈ c.run '' Icc 0 r := by
  induction M with
  | nil => exact ⟨0, ⟨le_rfl, zero_le_one⟩, zero_lt_one, Or.inl rfl, by simp⟩
  | cons a M ih =>
    obtain ⟨r, hr, hr1, hr2, h⟩ := ih fun h => hM (List.mem_cons_of_mem _ h)
    by_cases ha : a ∈ c.trace
    · obtain ⟨t, ht, hta⟩ := ha
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => hM (by
        rw [show c.finish = a by rw [← hta, h1]; rfl]; exact List.mem_cons_self)
      rcases le_total t r with htr | hrt
      · refine ⟨r, hr, hr1, hr2.imp id (List.mem_cons_of_mem _), fun m hm hmc => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨t, ⟨ht.1, htr⟩, hta⟩
        · exact h m hm hmc
      · refine ⟨t, ht, ht1, Or.inr (hta ▸ List.mem_cons_self), fun m hm hmc => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨t, ⟨ht.1, le_rfl⟩, hta⟩
        · exact image_mono (Icc_subset_Icc_right hrt) (h m hm hmc)
    · refine ⟨r, hr, hr1, hr2.imp id (List.mem_cons_of_mem _), fun m hm hmc => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd hmc ha
      · exact h m hm hmc

theorem discChord_closure {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    MapsTo (discChord x y) (closure half) (closure disc) :=
  (discChord_chart hx hy h).1.1.2.2.1.mapsTo.closure (continuous_discChord hx hy h)

/-- The sign of a boundary point in the chart of the caller. -/
theorem inverseOn_caller {F : SphereMap} (hF : CallerMap F) {x y z : ℂ} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hxy : x ≠ y) (hz : z ≠ y) (hz1 : ‖z‖ = 1) :
    InverseOn (F ∘ discChord x y) (closure half) (F (pt z)) = pt (chordCoord x y z) := by
  obtain ⟨_, hv⟩ := discChord_coord hx hy hxy hz
  have hm : pt (chordCoord x y z) ∈ closure half :=
    N6_1.pt_mem_closure_half' (chordCoord_im hx hy hxy hz hz1).ge
  have hs := Classical.epsilon_spec
    (p := fun u => u ∈ closure half ∧ (F ∘ discChord x y) u = F (pt z))
    ⟨pt (chordCoord x y z), hm, congrArg F hv⟩
  have hzc : pt z ∈ closure disc := by
    rw [N78Ray.closure_disc]; exact ⟨z, by simp [hz1], rfl⟩
  have h1 := hF.inj (discChord_closure hx hy hxy hs.1) hzc hs.2
  exact injective_discChord hx hy hxy (h1.trans hv.symm)

/-- **Exterior readouts are locally constant in the target.** -/
theorem near_readout {F : SphereMap} (hF : CallerMap F) {x : ℂ} {y : ℕ → ℂ} {p : ℕ → Curve}
    (h : DiskFan x y p) (K : Set Sph) (V : Window) (A : List DirectedPortion)
    (hA : ∀ a ∈ A, markerPoint a ∈ F '' disc) (i : ℕ) (hi : F (pt (y i)) ∉ onSphere V) :
    ∀ᶠ t in 𝓝 (y i), ∀ j, y j = t → F (pt (y j)) ∉ onSphere V →
      anchoredReadout K V (F '' disc) (F ∘ discChord x (y i)) A ((p i).map F) =
        anchoredReadout K V (F '' disc) (F ∘ discChord x (y j)) A ((p j).map F) := by
  have hsub : (disc : Set Sph) ⊆ closure disc := subset_closure
  choose! u hu huF using hA
  let M : List Sph := A.map u
  have hM : ∀ m ∈ M, m ∈ disc := by
    intro m hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    exact hu a ha
  have hfin : ∀ j, (p j).finish ∉ disc := by
    intro j hj
    rw [h.finish j, disc_iff, h.target j] at hj
    exact lt_irrefl _ hj
  obtain ⟨O, hO, hOM⟩ := near_target_list h.facts i M hM
  obtain ⟨r, hr, hr1, hr2, hlast⟩ := last_mark M fun hm => hfin i (hM _ hm)
  let c := (p i).part 0 r
  have hct : c.trace = (p i).run '' Icc 0 r := N15_1.trace_part _ le_rfl hr.1 hr.2
  have hcsub : c.trace ⊆ closure disc :=
    (prefix_trace_subset ⟨r, hr, rfl⟩).trans (h.inside i)
  have hcc : IsClosed c.trace := hct ▸ way_closed (p i) r
  let T : Set ℂ := {t | pt t ∈ c.trace}
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded (hcc.preimage OnePoint.continuous_coe) ?_
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset fun t ht => ?_
    have := hcsub ht
    rw [N78Ray.closure_disc] at this
    obtain ⟨s, hs, he⟩ := this
    exact OnePoint.coe_injective he ▸ hs
  have hyT : y i ∉ T := by
    intro ht
    have ht' : (p i).finish ∈ (p i).run '' Icc 0 r := by rw [h.finish i, ← hct]; exact ht
    obtain ⟨s, hs, he⟩ := ht'
    have := h.facts.simple i ⟨hs.1, hs.2.trans hr.2⟩ ⟨zero_le_one, le_rfl⟩ he
    linarith [hs.2]
  have hO' : pt ⁻¹' O ∈ 𝓝 (y i) :=
    by
    rw [h.finish i] at hO
    exact OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
  filter_upwards [side_locally_constant h.source (h.target i) (h.ne i) hTc hyT, hO']
    with t ht htO j hjt hjV
  subst hjt
  obtain ⟨_, hjT, hside⟩ := ht (h.target j)
  have hmarks := hOM j (by rw [h.finish j]; exact htO)
  -- the branch to y j contains the whole prefix
  obtain ⟨q, hq, hqe⟩ : ∃ q ∈ unitInterval, (p i).run r = (p j).run q := by
    rcases hr2 with h0 | hm
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
        rw [h0]; exact (h.start i).trans (h.start j).symm⟩
    · obtain ⟨q, hq, he⟩ := (hmarks _ hm).2 (mem_image_of_mem _ hr)
      exact ⟨q, hq, he.symm⟩
  have hsh : Shared (p i) (p j) r q := ⟨h.facts.simple i, h.facts.simple j, hr, hq,
    P222.common_prefix_eq (h.facts.simple i) (h.facts.simple j) (h.facts.meets i j) hr hq hqe⟩
  obtain ⟨r', q', hS, htr⟩ := shared_map hF (h.inside i) (h.inside j) (h.nontrivial i)
    (h.nontrivial j) hsh
  have htrace : ∀ k, ((p k).map F).trace = F '' (p k).trace := fun k =>
    N4_1.trace_map_compact compact_cdisc (h.inside k) hF.cont
  have hfinish : ∀ k, ((p k).map F).finish = F (pt (y k)) := by
    intro k
    obtain ⟨-, -, -, -, h1, hrun, -⟩ :=
      N5_4.mapped_prefix_clock compact_cdisc (h.inside k) hF.cont hF.inj (h.nontrivial k)
    have := hrun 1
    rw [h1] at this
    exact this.trans (congrArg F (h.finish k))
  have hyc : ∀ k, pt (y k) ∈ closure disc := fun k => h.finish k ▸ h.inside k (finish_mem _)
  have hmark : ∀ k, (∀ m ∈ M, m ∈ (p k).trace → m ∈ c.trace) → ∀ a ∈ A,
      markerPoint a ∈ ((p k).map F).trace → markerPoint a ∈ (((p i).map F).part 0 r').trace := by
    intro k hk a ha hm
    rw [htrace k, ← huF a ha] at hm
    obtain ⟨v, hv, hve⟩ := hm
    have hvu : v = u a := hF.inj (h.inside k hv) (hsub (hu a ha)) hve
    rw [htr, ← huF a ha]
    exact mem_image_of_mem F (hk _ (List.mem_map_of_mem ha) (hvu ▸ hv))
  have hout : ∀ k, y k ∉ T → ((p k).map F).finish ∉ (((p i).map F).part 0 r').trace := by
    intro k hk hm
    rw [htr, hfinish k] at hm
    obtain ⟨v, hv, hve⟩ := hm
    exact hk (show pt (y k) ∈ c.trace from hF.inj (hcsub hv) (hyc k) hve ▸ hv)
  refine hS.readout K V ?_ A (hmark i fun m hm hmi => hct ▸ hlast m hm hmi)
    (hmark j fun m hm hmj => hct ▸ hlast m hm ((hmarks m hm).1 hmj)) (hout i hyT) (hout j hjT)
    (by rw [hfinish i]; exact hi) (by rw [hfinish j]; exact hjV)
  intro z hz hzR
  rw [htr] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  have hvc := hcsub hv
  rw [N78Ray.closure_disc] at hvc
  obtain ⟨t, ht, rfl⟩ := hvc
  have ht1 : ‖t‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 ht) (not_lt.1 fun hl => ?_)
    have : F (pt t) ∈ F '' disc := mem_image_of_mem F ((disc_iff t).2 hl)
    rw [← hF.isOpen.interior_eq] at this
    exact hzR.2 this
  have htT : t ∈ T := hv
  change (0 < (value (InverseOn _ _ (F (pt t)))).re ↔ 0 < (value (InverseOn _ _ (F (pt t)))).re)
  rw [inverseOn_caller hF h.source (h.target i) (h.ne i) (fun he => hyT (he ▸ htT)) ht1,
    inverseOn_caller hF h.source (h.target j) (h.ne j) (fun he => hjT (he ▸ htT)) ht1]
  exact hside t htT ht1

end CriticalFK.P227
#print axioms CriticalFK.P227.near_readout
