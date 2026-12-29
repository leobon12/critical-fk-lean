import CriticalFK.P520Walk
import CriticalFK.P372
import CriticalFK.P193Laws
import CriticalFK.P03RegularChart
import CriticalFK.I01StatementsOrdinary

/-! P520. When the flags of the uniformized maps become small, eventually some finite primal walk
winds in the prototype band; every winding walk has at least one edge. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P520
open I01 S17

/-- `P372.strictlyFollows_oneTube` in any metric space. -/
theorem strictlyFollows_oneTube {X : Type*} [MetricSpace X] {A B V : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hV : IsOpen V) {p : C(unitInterval, X)} (h0 : p 0 ∈ A) (h1 : p 1 ∈ B)
    (hp : ∀ t, p t ∈ V) : ∃ r : ℝ, 0 < r ∧
      Follows ⟨(oneTube A B V).segments,
        (fun i => {x | Metric.closedBall x r ⊆ (oneTube A B V).port i}),
        (fun i => {x | Metric.closedBall x r ⊆ (oneTube A B V).tube i})⟩ p := by
  obtain ⟨a, ha, hA'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hA.mem_nhds h0)
  obtain ⟨b, hb, hB'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds h1)
  obtain ⟨c, hc, hV'⟩ := (isCompact_range p.continuous).exists_cthickening_subset_open hV
    (range_subset_iff.2 hp)
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), ![0, 1], ?_, rfl, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hA'
    · exact (Metric.closedBall_subset_closedBall
        ((min_le_right _ _).trans (min_le_left _ _))).trans hB'
  · intro i s _
    refine ((Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans (min_le_right _ _))).trans ?_).trans hV'
    exact Metric.closedBall_subset_cthickening (mem_range_self s) c

theorem follows_ends {X : Type*} [TopologicalSpace X] {A B V : Set X} {p : C(unitInterval, X)}
    (h : Follows (oneTube A B V) p) : p 0 ∈ A ∧ p 1 ∈ B ∧ ∀ t, p t ∈ V := by
  obtain ⟨t, -, h0, h1, hp, hs⟩ := h
  refine ⟨?_, ?_, fun s => hs (⟨0, Nat.one_pos⟩ : Fin 1) s ?_⟩
  · have := hp 0; rwa [h0] at this
  · have := hp (Fin.last _); rwa [h1] at this
  · change s ∈ Icc (t 0) (t (Fin.last 1))
    exact ⟨h0.symm ▸ s.2.1, h1.symm ▸ s.2.2⟩

theorem follows_of_ends {X : Type*} [TopologicalSpace X] {A B V : Set X} {p : C(unitInterval, X)}
    (h0 : p 0 ∈ A) (h1 : p 1 ∈ B) (hp : ∀ t, p t ∈ V) : Follows (oneTube A B V) p := by
  refine ⟨![0, 1], ?_, rfl, rfl, ?_, fun _ s _ => hp s⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact h0
    · exact h1

/-- A fine flag mesh carries a walk code through every tube of the chart. -/
theorem tube_code (q : WalkChart) {A B V : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hV : IsOpen V)
    (hc : IsPreconnected V) (hAV : A ⊆ V) (hBV : B ⊆ V) (hA0 : A.Nonempty) (hB0 : B.Nonempty)
    (hVq : V ⊆ (q.1 : Set ℂ)) : ∃ m : ℝ, 0 < m ∧ ∀ (k : ℕ) (x : FiniteSample k)
      (e : ST1.FlagSphere (ST1.representative x.1.1).1.val ≃ₜ ST1.Sphere),
      (∀ z, ST4.uniformization (ST1.representative x.1.1).1 x.1.2 z = e z) →
      FlagMeshAt (ST1.representative x.1.1).1 e m →
      ∃ w, walkAvailable x w q ∧ Follows (oneTube (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B)
        (Subtype.val ⁻¹' V)) (walkDraw x w q) := by
  obtain ⟨a, ha⟩ := hA0
  obtain ⟨b, hb⟩ := hB0
  have hj : JoinedIn V a b := (hV.isConnected_iff_isPathConnected.1 ⟨⟨a, hAV ha⟩, hc⟩).joinedIn
    a (hAV ha) b (hBV hb)
  obtain ⟨p, hp⟩ := hj
  let c : ℂ → ST1.Sphere := fun z => pt z
  have hco : IsOpenEmbedding c := OnePoint.isOpenEmbedding_coe
  let γ : C(unitInterval, ST1.Sphere) := ⟨fun t => c (p t), hco.continuous.comp p.continuous⟩
  obtain ⟨r, hr, hf⟩ := strictlyFollows_oneTube (hco.isOpenMap _ hA) (hco.isOpenMap _ hB)
    (hco.isOpenMap _ hV) (p := γ) ⟨a, ha, congrArg c p.source.symm⟩
    ⟨b, hb, congrArg c p.target.symm⟩ (fun t => ⟨p t, hp t, rfl⟩)
  refine ⟨r / 2, half_pos hr, fun k x e he hm => ?_⟩
  obtain ⟨γ', hd, hf'⟩ := P368.follow_tube hm (by linarith : 2 * (r / 2) ≤ r) hf
  obtain ⟨h0, h1, hV'⟩ := follows_ends hf'
  obtain ⟨w, hw, w0, w1, wr⟩ := code_of_draws x q he hd (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨z, hz, hzt⟩ := hV' t
    exact ⟨⟨z, hVq hz⟩, hzt⟩)
  have back : ∀ {S : Set ℂ} {t : unitInterval}, P502.chartEmbedding q (walkDraw x w q t) ∈ c '' S →
      (walkDraw x w q t).1 ∈ S := by
    rintro S t ⟨z, hz, hzt⟩
    exact hco.injective hzt ▸ hz
  refine ⟨w, hw, follows_of_ends (back (w0 ▸ h0)) (back (w1 ▸ h1)) fun t => back ?_⟩
  obtain ⟨s, hs⟩ := wr t
  exact hs ▸ hV' s

instance : Nonempty S09.SphereSample := by
  have := P193.sphereSamplingLaw_probability
  exact nonempty_of_isProbabilityMeasure S09.sphereSamplingLaw

/-- One finite map, as data on a one-point space. -/
def pointData (k : ℕ) (s : FiniteSample k) : SpatialData Unit where
  index _ := k
  law := Measure.dirac ()
  finite _ _ := s
  limit _ := Classical.choice inferInstance
  placement _ _ := (P502.uniformization_homeomorph (ST1.representative s.1.1).1 s.1.2).choose

/-- The band of the prototype lies in the prototype chart (centre 10, radii 1 and 2). -/
theorem band_subset {w : ℂ} (h : dist w prototypeShell.center < 2) :
    w ∈ (prototypeChart.1 : Set ℂ) := by
  have h' : dist w 10 < 2 := h
  first
  | exact mem_univ _
  | (change w ∈ (S01.sampledPlaneWindow : Set ℂ)
     rw [P03.sampledPlaneWindow_coe]
     rintro (rfl | rfl)
     · rw [dist_eq_norm] at h'; norm_num at h'
     · rw [dist_eq_norm] at h'; norm_num at h')

/-- One mesh size is enough for a winding walk in the band, for all finite maps at once. -/
theorem winding_of_mesh (hS : I01.PrimalReaders) : ∃ m : ℝ, 0 < m ∧ ∀ (z : PalmSample)
    (e : ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val ≃ₜ ST1.Sphere),
    (∀ y, ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 y = e y) →
    FlagMeshAt (ST1.representative z.2.1.1.1).1 e m →
    windingCost palmPassage z 0 shellGeometry prototypeShell < ∞ := by
  obtain ⟨R, hRa, hRb⟩ := P372.exists_radii
    (x := shellGeometry.inner * prototypeShell.radius)
    (y := shellGeometry.outer * prototypeShell.radius)
    (by norm_num [shellGeometry, prototypeShell]) (by norm_num [shellGeometry, prototypeShell])
  have hsub : ∀ i, P372.tube prototypeShell.center R i ⊆ (prototypeChart.1 : Set ℂ) := by
    intro i w hw
    have := ((P372.tube_facts prototypeShell.center R i).2.2.2.2.2.2.2.2.2 w hw).2
    rw [hRb] at this
    exact band_subset (by simpa [shellGeometry, prototypeShell] using this)
  choose m hm hcode using fun i => by
    obtain ⟨o, o0, o1, c, s0, s1, n0, n1, -, -⟩ := P372.tube_facts prototypeShell.center R i
    exact tube_code prototypeChart o0 o1 o c s0 s1 n0 n1 (hsub i)
  have hmin : ∃ m' : ℝ, 0 < m' ∧ ∀ i < 8, m' ≤ m i := by
    refine ⟨(Finset.range 8).inf' ⟨0, by simp⟩ m, ?_, fun i hi =>
      Finset.inf'_le _ (Finset.mem_range.2 hi)⟩
    exact (Finset.lt_inf'_iff _).2 fun i _ => hm i
  obtain ⟨m', hm', hle⟩ := hmin
  refine ⟨m', hm', fun z e he hmesh => ?_⟩
  have h8 : ∀ i < 8, ∃ w, walkAvailable z.2.1 w prototypeChart ∧
      Follows (P372.piece prototypeChart.1 prototypeShell.center R i)
        (walkDraw z.2.1 w prototypeChart) := fun i hi =>
    hcode i z.1 z.2.1 e he fun t x hx y hy => (hmesh t x hx y hy).trans (hle i hi)
  have : Nonempty WalkCode := ⟨default⟩
  choose! v hv hf using h8
  have hE := (hS Unit (pointData _ z.2.1) (fun _ => measurable_const) prototypeChart (fun _ => 1)).2
  obtain ⟨w, hw, hW, -⟩ := P372.circuit_of_followers (ω := ()) (j := 0) hE hRa hRb (v := v) hv hf
  exact (iInf_le_of_le w (iInf_le_of_le hw (iInf_le_of_le hW le_rfl))).trans_lt
    (ENNReal.natCast_lt_top _)

/-- A walk without edges does not wind. -/
theorem winding_pos (z : PalmSample) :
    1 ≤ windingCost palmPassage z 0 shellGeometry prototypeShell := by
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun hW => ?_
  have hne : w.steps.length ≠ 0 := by
    intro h0
    have hnil : w.steps.isEmpty = true := by
      rw [List.isEmpty_iff]; exact List.length_eq_zero_iff.1 h0
    obtain ⟨u, v, huv⟩ := P372.winds_far hW
    have hcon : ∀ t, P502.chartEmbedding prototypeChart (walkDraw z.2.1 w prototypeChart t) =
        vertexLocation z.2.1 (dartOf z.1 w.start) := fun t => by
      rw [P502.walkDraw_embedded, dite_eq_left hw.2]
      simp [walkPoint, hnil]
    have he : walkDraw z.2.1 w prototypeChart u = walkDraw z.2.1 w prototypeChart v :=
      (P502.chartEmbedding_open prototypeChart).injective ((hcon u).trans (hcon v).symm)
    change 2 * (shellGeometry.inner * prototypeShell.radius) ≤
      dist (walkDraw z.2.1 w prototypeChart u).1 (walkDraw z.2.1 w prototypeChart v).1 at huv
    rw [he, dist_self] at huv
    norm_num [shellGeometry, prototypeShell] at huv
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hne

end CriticalFK.P520
