import CriticalFK.P1867Arc
import CriticalFK.P1867Dense
import CriticalFK.P1697Typical
import CriticalFK.P1819Fit
import CriticalFK.P1343Ring
import CriticalFK.P1481

/-! P1867: the ring of a face step at one good sample is a `RingRun` over its child. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1867
open I01 P1823 P1377
open P560 (labelAt)
open P1480 (turnTo FaceAt)

/-- One good sample. -/
structure Seen {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop where
  typ : P1697.Typ p ω
  slice : SliceBalance p ω
  mesh : RingMesh p ω
  full : ∀ A, Full01 (P964.limT (p.limit ω) A)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The labels are dense in the rim of a fresh disk. -/
theorem Seen.dense (S : Seen p ω) {b : S12.Address} (hf : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) b = some c ∧ c.fresh = true) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, labelAt (p.limit ω).tree b n ∈ Ioo u v := by
  intro u v hu huv hv
  obtain ⟨j, ⟨c, h1, h2⟩, h3⟩ := (hf.and (P964.fresh_fin S.typ.conv (S.typ.keyed b))).exists
  have h0 : (P964.limT (p.limit ω) b).1 ≠ 0 := by simpa [h1, h2] using h3
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn huv
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn q2
  obtain ⟨n, X, ⟨hX1, hX2⟩, hX⟩ := S.full b h0 q r (by exact_mod_cast hu.trans q1.le) (by exact_mod_cast r1) (by exact_mod_cast r2.le.trans hv)
  rw [(P1697.keyed_label S.typ b n).1] at hX
  cases Sum.inr_injective hX
  exact ⟨n, q1.trans hX1, hX2.trans r2⟩

/-- Sign and direction of a node are those of the callers. -/
theorem Seen.bits (S : Seen p ω) (b : S12.Address) : ∃ v, (p.limit ω).tree b = .inr v ∧ ∀ᶠ j in atTop, ∃ c,
    finiteCaller (p.finite j ω) b = some c ∧ c.positive = v.2.1 ∧ callerDirection (p.finite j ω).2.1 c = v.2.2.1 := by
  obtain ⟨v, hv, -⟩ := P964.present S.typ.conv.good b
  obtain ⟨h1, h2⟩ := P873.node_limit hv (S.typ.conv.node b)
  have c1 : Continuous fun v : S12.PrimaryNode => v.2.1 := by fun_prop
  have c2 : Continuous fun v : S12.PrimaryNode => v.2.2.1 := by fun_prop
  refine ⟨v, hv, ?_⟩
  filter_upwards [h2, ((c1.tendsto _).comp h1).eventually (p := fun β => β = v.2.1) (mem_nhds_discrete.2 rfl),
    ((c2.tendsto _).comp h1).eventually (p := fun β => β = v.2.2.1) (mem_nhds_discrete.2 rfl)] with j ⟨c, hc⟩ h3 h4
  refine ⟨c, hc, ?_, ?_⟩
  · simpa only [Function.comp, finitePrimary, hc, Sum.elim_inr, id, callerNode] using h3
  · simpa only [Function.comp, finitePrimary, hc, Sum.elim_inr, id, callerNode] using h4

/-- On which side of its caller the disk was cut off. -/
def leftBit (t : S12.PrimaryInput) (b : S12.Address) : Bool := (t b).elim (fun _ => false) fun v => !v.2.2.1

theorem leftBit_measurable (b : S12.Address) : Measurable fun t : S12.PrimaryInput => leftBit t b := by
  have h : Measurable (Sum.elim (fun _ => false) fun v => !v.2.2.1 : Unit ⊕ S12.PrimaryNode → Bool) :=
    measurable_const.sumElim ((measurable_of_countable (!·)).comp measurable_snd.snd.fst)
  exact h.comp (measurable_pi_apply b)

/-- The place of one label, from the finite to the limit tree. -/
theorem Seen.place (S : Seen p ω) {b : S12.Address} {n : ℕ} (hn : labelAt (p.limit ω).tree b n ∈ Ioo (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) b = some c → ∃ t, c.targetAt (p.finite j ω).2.1 n = some t ∧ t ∈ c.disk.boundary ∧
      |(c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 - labelAt (p.limit ω).tree b n| ≤ η := by
  have h := P1697.label_lim' S.typ b n
  filter_upwards [h.eventually_lt_const hn.2, h.eventually_const_lt hn.1, Metric.tendsto_nhds.1 h η hη] with j h1 h0 h2 c hc
  rcases ht : c.targetAt (p.finite j ω).2.1 n with _ | t
  · exfalso
    have : labelAt (P1697.tr p ω j) b n = 1 := by
      simp only [P1697.tr, labelAt, finitePrimary, hc, callerNode, ht, Sum.elim_inr, Sum.elim_inl]
    linarith
  · have e : labelAt (P1697.tr p ω j) b n = (c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 := P1697.label_fin hc ht
    rw [e] at h1 h2 h0
    refine ⟨t, rfl, List.idxOf_lt_length_iff.1 ?_, by rw [Real.dist_eq] at h2; exact h2.le⟩
    rw [P656.boundary_length]
    have hp : (0:ℝ) < c.disk.filling.1 := by
      rcases (Nat.cast_nonneg (α := ℝ) c.disk.filling.1).eq_or_lt with h | h
      · rw [← h, div_zero] at h0; exact absurd h0 (lt_irrefl _)
      · exact h
    rw [div_lt_one hp] at h1
    exact_mod_cast h1

/-- A face step with everything which is read of it, its side left open. -/
def StepAt (y : PalmSample) (A b : S12.Address) (R : RingPanel (ST1.representative y.2.1.1.1)) : Prop :=
  ∃ (l : ℕ) (z : _) (e : _) (s : F14.Side) (runs : List ℕ), requestState y A l = some z ∧ (requestTrace y A)[l]? = some e ∧
    e.step = .face s runs ∧ finiteCaller y b = some (freshCaller y.2.1 e.child true) ∧
    R = facePanel y.2.1 z e ∧ R.outer = runs.length ∧ 0 < e.child.filling.1

/-- **The ring of a face step.** -/
theorem Seen.face_run (S : Seen p ω) {A b : S12.Address} {ρ : ℝ} (hρ : 0 < ρ)
    {R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)}
    (hR : Tendsto (fun j => ((R j).outer : ℝ) / p.scale j) atTop (𝓝 ρ)) (hF : ∀ᶠ j in atTop, StepAt (p.finite j ω) A b (R j)) :
    RingRun p ω b (leftBit (p.limit ω).tree b) ρ R := by
  have hP := S.typ.base.scale
  obtain ⟨v, hv, hb⟩ := S.bits b
  have hside : ∀ᶠ j in atTop, FaceAt (p.finite j ω) A b (R j) (leftBit (p.limit ω).tree b) := by
    filter_upwards [hF, hb] with j ⟨l, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩ ⟨c, k1, _, k3⟩
    obtain ⟨hev, hz⟩ := P872.request_step h1 h2
    have hs := P1480.face_side hz hev h3 h7
    cases h4.symm.trans k1
    change (true && physicalDirection (p.finite j ω).2.1 e.child.outerFlag) = _ at k3
    refine ⟨l, z, e, runs, h1, h2, ?_, h4, h5, h6, h7⟩
    have e1 : leftBit (p.limit ω).tree b = !v.2.2.1 := by unfold leftBit; rw [hv]; rfl
    rw [h3, e1, ← k3, hs]
    generalize physicalDirection (p.finite j ω).2.1 e.child.outerFlag = β
    cases β <;> rfl
  have hr := hR.eventually_const_lt (half_lt_self hρ)
  refine ⟨hP, hρ, hR, ?_, fun ε hε => ?_, fun n hn δ hδ => ?_, S.dense ?_, ?_⟩
  · filter_upwards [hF, hr, hP.eventually_gt_atTop 0] with j ⟨l, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9
    obtain ⟨hev, hz⟩ := P872.request_step h1 h2
    obtain ⟨-, f, g, ⟨⟨_, _, -, -, -, -, h, -⟩⟩⟩ := P1343.face_tidy hev h3
    have hO : 0 < runs.length := by
      rw [h6, lt_div_iff₀ h9] at h8
      have : (0:ℝ) < runs.length := lt_trans (by positivity) h8
      exact_mod_cast this
    rw [h6, h5]
    exact fun i => h i hO
  · obtain ⟨s, hs, h⟩ := (S.mesh ε hε).2 A
    refine ⟨s, hs, ?_⟩
    filter_upwards [h, hF] with j h ⟨l, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩ lo hi hl
    rw [h5]; exact h l z e h1 h2 lo hi hl
  · set X := labelAt (p.limit ω).tree b n with hX
    set η := min (δ / 4) (X / 2) with hη
    have h0 : 0 < η := lt_min (by positivity) (by linarith [hn.1])
    have h1 : η ≤ δ / 4 := min_le_left _ _
    have h2 : η ≤ X / 2 := min_le_right _ _
    filter_upwards [hside, S.place hn h0, (S.slice (δ * ρ / 24) (by positivity)).2 A, hr, hP.eventually_gt_atTop (8 / (δ * ρ)),
      hP.eventually_gt_atTop 0, hb] with j g1 g2 g3 g4 g5 g6 ⟨c, hc, _⟩
    obtain ⟨t, t1, t2, t3⟩ := g2 c hc
    obtain ⟨o, o1, o2, o3, o4⟩ := P1480.entry_over g1 (E := δ * ρ / 24 * p.scale j) (by positivity)
      (fun e he side runs hs lo hi k1 k2 => (g3 e he side runs hs lo hi k1 k2).le) hc t1 t2 t3 (h2.trans_lt (by linarith [hn.1]))
    have hcell : listEdge (p.finite j ω) b n = targetEdge (p.finite j ω).2.1 c n := by
      unfold listEdge; rw [hc]; ext y; simp
    refine ⟨o, o1, o2.trans_lt ?_, hcell ▸ o3, hcell ▸ o4⟩
    rw [lt_div_iff₀ g6] at g4
    have hO : (0 : ℝ) < (R j).outer := by nlinarith
    have h7 : (3 * (δ * ρ / 24 * p.scale j) + 1) / ((R j).outer : ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ hO]
      rw [div_lt_iff₀ (by positivity)] at g5
      nlinarith [mul_lt_mul_of_pos_left g4 hδ]
    linarith
  · filter_upwards [hF] with j ⟨l, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩ using ⟨_, h4, rfl⟩
  · refine .inr (.inr ?_)
    obtain ⟨j, ⟨l, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩, c, k1, k2, -⟩ := (hF.and hb).exists
    cases h4.symm.trans k1
    unfold SignAt; rw [hv]; exact k2.symm

end CriticalFK.P1867
#print axioms CriticalFK.P1867.Seen.face_run
