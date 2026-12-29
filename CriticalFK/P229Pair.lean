import CriticalFK.P229Frontier
import CriticalFK.P229Fields

/-! P229: two caller branches in two charts of one field on U: equal components have equal
perimeters, and matched segments with partners for all cuts are linked. Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S05 S07 S11
open S04 (DiskAut autMap)
open P100 (state)
open P112 (Cht)
open P230 (rawT size posi qT)
open P223 (Fits)
open MoT (chg chg_comp chg_id)

variable {q₁ q₂ : QuantumChart} {D₁ D₂ U : Window} {d d' : MarkedD} {g g' : Geometry}
  {a b c e : ℝ≥0}

/-- A cut of a caller branch, in terms of the domains. -/
theorem off_facts (A : Able d g) {n : ℕ} {ch : PinchDisk S05.D}
    (h : (cutReadout 2 (d, g)).exploration.offspring n = some ch) :
    P100.Cuts d g (rationalPoint n) ∧
      ch.chart = componentChart (bornRegion d g (rationalPoint n)) ∧
      ch.chart '' IGBlueprint.D = bornRegion d g (rationalPoint n) ∧
      ch.perimeter = size d g n ∧ ch.time = qT d g n ∧
      P231.Intr (pulledDisk 2 d.1.1 (componentChart (bornRegion d g (rationalPoint n)))) ∧
      (ch.positive = true → n ∈ posi d g) := by
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some ch at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := P230.raw_fields hx
  have h4 := A.cuts n x hx
  have h5 : x.disk.1 = pulledDisk 2 d.1.1 (componentChart (bornRegion d g (rationalPoint n))) := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  have h6 : x.chart = componentChart (bornRegion d g (rationalPoint n)) := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  refine ⟨h1, h6, ?_, h3, ?_, h5 ▸ h4, fun hp => ⟨x, hx, hp⟩⟩
  · show x.chart '' _ = _
    rw [h6, P104.ball_eq]
    exact (h1.chart A.marks A.fin.fair).bij.image_eq
  · show (quantumClock 2 d g x.time).toNNReal = _
    rw [h2]; rfl

/-- Two caller branches on one field. -/
structure Duo (q₁ q₂ : QuantumChart) (U : Window) (d d' : MarkedD) (g g' : Geometry) : Prop where
  A : Able d g
  A' : Able d' g'
  disk : d.1.1 = q₁.disk
  disk' : d'.1.1 = q₂.disk
  E : Emb q₁.embed
  E' : Emb q₂.embed
  /-- One region read in both charts. -/
  aut : ∀ {V₁ V₂ : Set ℂ} {χ₁ χ₂ : ℂ → ℂ}, Cht V₁ χ₁ → Cht V₂ χ₂ → V₁ ⊆ IGBlueprint.D →
    V₂ ⊆ IGBlueprint.D → q₁.embed '' V₁ = q₂.embed '' V₂ → q₁.embed '' V₁ ⊆ onSphere U →
    ∃ θ : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → q₁.embed (χ₁ (autMap θ z)) = q₂.embed (χ₂ z)) ∧
      unitField 2 (pulledDisk 2 d'.1.1 χ₂) =
        chg 2 dWin (autMap θ) (unitField 2 (pulledDisk 2 d.1.1 χ₁))

theorem duo_of (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) {L₁ L₂ : PlaneField}
    (p₁ : q₁.Pulls 2 L₁ (unitField 2 q₁.disk)) (p₂ : q₂.Pulls 2 L₂ (unitField 2 q₂.disk))
    (hL : restrictField U L₁ = restrictField U L₂) (A : Able d g) (A' : Able d' g')
    (e₁ : d.1.1 = q₁.disk) (e₂ : d'.1.1 = q₂.disk) : Duo q₁ q₂ U d d' g g' :=
  ⟨A, A', e₁, e₂, fits_emb h₁, fits_emb h₂, fun c₁ c₂ v₁ v₂ e hU => by
    rw [e₁, e₂]; exact region_aut h₁ h₂ p₁ p₂ hL c₁ c₂ v₁ v₂ e hU⟩

theorem size_mass (d : MarkedD) (g : Geometry) (n : ℕ) : size d g n =
    (((pulledDisk 2 d.1.1 (componentChart (bornRegion d g (rationalPoint n)))).2.2 : Measure ℂ) univ).toReal := rfl

theorem Duo.sizes (T : Duo q₁ q₂ U d d' g g') :
    SameSizes (cutReadout 2 (d, g)) (cutReadout 2 (d', g')) q₁.embed q₂.embed U := by
  intro n m ch dh hn hm hU h
  obtain ⟨a1, -, a3, a4, -, a6, -⟩ := off_facts T.A hn
  obtain ⟨b1, -, b3, b4, -, b6, -⟩ := off_facts T.A' hm
  rw [a3] at hU
  rw [a3, b3] at h
  obtain ⟨θ, -, hθ⟩ := T.aut (a1.chart T.A.marks T.A.fin.fair) (b1.chart T.A'.marks T.A'.fin.fair)
    a1.sub b1.sub h (subset_closure.trans hU)
  rw [a4, b4, size_mass, size_mass, a6.mass b6 hθ]

theorem Duo.apart (T : Duo q₁ q₂ U d d' g g') : Apart (cutReadout 2 (d, g)) q₁.embed := by
  intro n m ch dh hn hm h
  obtain ⟨a1, -, a3, -⟩ := off_facts T.A hn
  obtain ⟨b1, -, b3, -⟩ := off_facts T.A hm
  rw [a3, b3] at h
  have h1 := (T.E.inj.image_eq_image_iff (cut_ball a1) (cut_ball b1)).1 h
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some ch at hn
  change (rawCut 2 d g m).map (pinchChild 2 d g) = some dh at hm
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 hn
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hm
  exact P100.raw_index hx hy h1

theorem Duo.symm (T : Duo q₁ q₂ U d d' g g') : Duo q₂ q₁ U d' d g' g := by
  refine ⟨T.A', T.A, T.disk', T.disk, T.E', T.E, fun c₁ c₂ v₁ v₂ e hU => ?_⟩
  obtain ⟨θ, h1, h2⟩ := T.aut c₂ c₁ v₂ v₁ e.symm (e ▸ hU)
  refine ⟨P88.autI θ, fun z hz => ?_, ?_⟩
  · have := h1 (autMap (P88.autI θ) z) (P100.aut_le _ hz)
    rw [P100.aut_right θ hz] at this
    exact this.symm
  · rw [h2, chg_comp 2 (P88.conf_aut θ) (P88.conf_aut (P88.autI θ))]
    refine ((MoT.S03S2.chg_congr' 2 (fun z hz => ?_) _).trans (chg_id 2 _)).symm
    exact P88.autMap_autI θ (P88.mem_disk.1 hz).le

/-- The partners of the cuts, on the raw clock. -/
theorem Duo.partner (T : Duo q₁ q₂ U d d' g g') (hb : (b : ℝ≥0∞) < duration 2 d g)
    (ha : (a : ℝ≥0∞) < duration 2 d g)
    (h : SharedJumps (cutReadout 2 (d, g)) (cutReadout 2 (d', g')) q₁.embed q₂.embed a b c e U ∅ ∅)
    {n : ℕ} (hn : n ∈ posi d g) (hr : rawT d g n ∈ Ioc (completeAt 2 d g a) (completeAt 2 d g b)) :
    ∃ m ∈ posi d' g', q₁.embed '' bornRegion d g (rationalPoint n) =
      q₂.embed '' bornRegion d' g' (rationalPoint m) ∧ size d g n = size d' g' m := by
  obtain ⟨i, ch, h1, h2, h3, h4, h5⟩ := P230.posi_jump T.A.matched hn
  have hq : qT d g n ∈ Ioc a b := by
    constructor
    · rw [← NNReal.coe_lt_coe, qT_coe T.A]; exact lt_clock T.A ha hr.1
    · rw [← NNReal.coe_le_coe, qT_coe T.A, ← clock_complete T.A hb]; exact clock_mono T.A hr.2
  obtain ⟨ch', hc⟩ := component_some T.A.matched h4
  obtain ⟨n', k1, k2, k3⟩ := component_mem hc
  obtain rfl : n = n' := P230.jump_unique T.A.matched h1 k1 (h2.trans k2.symm) (h3.trans k3.symm)
  obtain rfl : ch = ch' := Option.some.inj (h1.symm.trans k1)
  obtain ⟨hU, t', -, -, dh, hd, -, hp, he⟩ := h _ _ _ hq hc (Finset.notMem_empty _)
  obtain ⟨m, l1, -, -⟩ := component_mem hd
  obtain ⟨-, -, a3, a4, -⟩ := off_facts T.A h1
  obtain ⟨-, -, b3, b4, -, -, b7⟩ := off_facts T.A' l1
  have hpos : ch.positive = true := (component_jump T.A.matched hc).2.2.2 (by
    rw [← h5]
    have := (component_jump T.A.matched hc).2.1
    rw [a4, ← h5] at this
    rcases (abs_nonneg (size d g n)).lt_or_eq with k | k
    · rw [this]; exact k
    · exact absurd (h5.symm.trans (abs_eq_zero.1 k.symm)) h4.2.2)
  refine ⟨m, b7 (hp ▸ hpos), by rw [← a3, ← b3]; exact he, ?_⟩
  rw [← a4, ← b4]
  exact T.sizes n m ch dh h1 l1 hU he

/-- **The link of two matched segments** with one frontier at the beginning. -/
theorem Duo.link (T : Duo q₁ q₂ U d d' g g') (hab : a ≤ b) (hce : c ≤ e)
    (hb : (b : ℝ≥0∞) < duration 2 d g) (he : (e : ℝ≥0∞) < duration 2 d' g')
    (hs : fullSegment (cutReadout 2 (d, g)) q₁.embed a b =
      fullSegment (cutReadout 2 (d', g')) q₂.embed c e)
    (h : SharedJumps (cutReadout 2 (d, g)) (cutReadout 2 (d', g')) q₁.embed q₂.embed a b c e U ∅ ∅)
    (h' : SharedJumps (cutReadout 2 (d', g')) (cutReadout 2 (d, g)) q₂.embed q₁.embed c e a b U ∅ ∅)
    (hF : SameFrontier (cutReadout 2 (d, g)) (cutReadout 2 (d', g')) q₁.embed q₂.embed a c U) :
    Link q₁.embed q₂.embed d d' g g' (completeAt 2 d g a) (completeAt 2 d g b)
        (completeAt 2 d' g' c) (completeAt 2 d' g' e) ∧
      q₁.embed '' targetComponent d g (completeAt 2 d g a) ⊆ onSphere U := by
  have ha : (a : ℝ≥0∞) < duration 2 d g := (ENNReal.coe_le_coe.2 hab).trans_lt hb
  have hc : (c : ℝ≥0∞) < duration 2 d' g' := (ENNReal.coe_le_coe.2 hce).trans_lt he
  obtain ⟨X, Y, h1, h2, h3, h4, -, h6⟩ := hF
  obtain rfl : stateAt 2 d g (completeAt 2 d g a) = X :=
    Option.some.inj ((remaining_eq a ha).symm.trans h1)
  obtain rfl : stateAt 2 d' g' (completeAt 2 d' g' c) = Y :=
    Option.some.inj ((remaining_eq c hc).symm.trans h2)
  have im : ∀ {d : MarkedD} {g : Geometry} (_ : Able d g) (s : ℝ≥0),
      (stateAt 2 d g s).chart '' IGBlueprint.D = targetComponent d g s := fun {d g} A s => by
    rw [P104.ball_eq]
    exact (P100.target_chart A.marks A.fin.gen s).bij.image_eq
  rw [im T.A, im T.A'] at h3
  rw [im T.A] at h4
  have lim : ∀ {f : ℂ → Sph} {d : MarkedD} {g : Geometry} (_ : Emb f) (_ : Able d g) (s : ℝ≥0),
      Tendsto id (spherePrimeAccess (f ∘ (stateAt 2 d g s).chart) (stateAt 2 d g s).target)
        (𝓝 (f d.2)) ∧ (spherePrimeAccess (f ∘ (stateAt 2 d g s).chart)
          (stateAt 2 d g s).target).NeBot := by
    intro f d g E A s
    obtain ⟨m1, m2, -⟩ := state_marks A.marks A.fin.gen s
    have m1' : ‖(stateAt 2 d g s).target‖ = 1 := m1
    have m2' : (stateAt 2 d g s).chart (stateAt 2 d g s).target = d.2 := m2
    have hcl : (stateAt 2 d g s).target ∈ closure IGBlueprint.D := by
      rw [P112.closureD, mem_closedBall_zero_iff]; exact m1'.le
    have hne : (𝓝[IGBlueprint.D] (stateAt 2 d g s).target).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine ⟨?_, hne.map _⟩
    show Tendsto id (Filter.map _ _) _
    rw [tendsto_map'_iff, ← m2']
    refine (E.cont.tendsto _).comp ?_
    exact ((P100.target_chart A.marks A.fin.gen s).cont _
      (mem_closedBall_zero_iff.2 m1'.le)).tendsto.mono_left (nhdsWithin_mono _ (by
        rw [P104.ball_eq]; exact Metric.ball_subset_closedBall))
  have ht : q₁.embed d.2 = q₂.embed d'.2 := by
    obtain ⟨l1, n1⟩ := lim T.E T.A (completeAt 2 d g a)
    obtain ⟨l2, -⟩ := lim T.E' T.A' (completeAt 2 d' g' c)
    rw [← h6] at l2
    exact tendsto_nhds_unique l1 l2
  exact ⟨⟨T.A, T.A', T.E, T.E', P103.completeAt_mono 2 d g hab hb,
    P103.completeAt_mono 2 d' g' hce he, h3, ht, hs, fun n hn hr => T.partner hb ha h hn hr,
    fun n hn hr => T.symm.partner he hc h' hn hr⟩, subset_closure.trans h4⟩

end CriticalFK.P229
