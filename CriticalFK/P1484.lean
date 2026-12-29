import CriticalFK.P1484Run
import CriticalFK.P1374
import CriticalFK.P1375Plan

/-! P1484: `P1375.Gap3`. A finite pool of later detached primary children covers each survivor. No hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1484
open S48 S07 S08 I01 P1153 P1374 P1375

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- **Points of a survivor are near one child which is detached later.** -/
theorem survivor_hit (g : Base p ω) (net : Flags p ω) (hM : SweepMesh p ω) (hE : EndMesh p ω)
    (hv : (p.limit ω).tree a = .inr v) {n : S12.Address} (hfo : P873.Follows p ω n a)
    (hD : ∀ u τ : ℝ≥0, u < τ → (τ : ℝ) ≤ (life v).toReal → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0)
    {f : ℕ → ℕ} {s : ℝ≥0} (hf : End p ω a v f s) (hs : (s : ℝ) < (life v).toReal) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere}
    (hz : ∀ᶠ N in (V : Filter ℕ), ∃ y, requestState (p.finite (J N) ω) a (f (J N)) = some y ∧
      z N ∈ p.placement ω (J N) '' y.disk.cell) :
    ∃ A, ∀ᶠ N in (V : Filter ℕ), Hit p ω a A (f (J N)) ε (J N) (z N) := by
  obtain ⟨hfin, t, ht0, ht, hend⟩ := hE a ε hε v hv
  have ht' : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht
  -- a jump after both times
  obtain ⟨σ, ⟨h1, h2⟩, h0⟩ := hD (max s t.toNNReal) (life v).toNNReal
    (max_lt (NNReal.coe_lt_coe.1 hs) (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ ht0.le]))) le_rfl
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  have h2' : (σ : ℝ) < (life v).toReal := NNReal.coe_lt_coe.2 h2
  have h4' : t < σ := by have := NNReal.coe_lt_coe.2 h4; rwa [Real.coe_toNNReal _ ht0.le] at this
  have htop : σ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  obtain ⟨K, m, hK, hm⟩ := jump_kid g hv htop h0
  have hKe : End p ω a v K σ := Or.inr ⟨h0, K, 0, zero_le_one, hK, Eventually.of_forall fun j => rfl⟩
  have hT := T_atTop g.scale
  have hlt := lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 h3)
  have hlate : ∀ᶠ j in atTop, t * F05.peelingTime (p.scale j) ≤ K j := by
    filter_upwards [(at_tendsto g hv hK).eventually_const_lt h4', hT.eventually_gt_atTop 0] with j h5 h6
    exact ((lt_div_iff₀ h6).1 h5).le
  -- before the jump, or in the late survivor
  have hor : ∀ᶠ N in (V : Filter ℕ),
      z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (K (J N)) ∨
        Hit p ω a (P873.child a m) (f (J N)) ε (J N) (z N) := by
    filter_upwards [hz, hJ.eventually hm, hJ.eventually hlt, hJ.eventually hlate, hJ.eventually hend, hJ.eventually hfo]
      with N ⟨y, hy, q, hq, hqz⟩ ⟨e, c, q1, q2, q3⟩ h5 h6 h7 h8
    obtain ⟨w, hw, hw1, -⟩ := child_sub h8 (le_of_lt h5) hy q1
    rcases (state_cover h8 (le_of_lt h5) hy hw).2 hq with h9 | h9
    · exact Or.inl ⟨q, h9, hqz⟩
    · obtain ⟨y', hy'⟩ := cell_nonempty e.child
      refine Or.inr ⟨K (J N), e, c, le_of_lt h5, q1, q2, q3, y', hy', ?_⟩
      rw [← hqz]
      exact h7 _ w h6 hw _ (mem_image_of_mem _ h9) _ (mem_image_of_mem _ (hw1 hy'))
  rcases Ultrafilter.eventually_or.1 hor with h5 | h5
  · exact window_hit g net hM hv hf hKe htop
      (fun u τ h6 h7 => hD u τ h6 ((NNReal.coe_le_coe.2 h7).trans h2'.le)) hε hJ h5
  · exact ⟨_, h5⟩

/-- A finite pool from subsequences of points. -/
theorem pool_of {D : ℕ → Set ST1.Sphere} {Q : S12.Address → ℕ → ST1.Sphere → Prop}
    (h : ∀ (V : Ultrafilter ℕ) (J : ℕ → ℕ), Tendsto J V atTop → ∀ z : ℕ → ST1.Sphere,
      (∀ N, z N ∈ D (J N)) → ∃ A, ∀ᶠ N in (V : Filter ℕ), Q A (J N) (z N)) :
    ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ z ∈ D j, ∃ A ∈ F, Q A j z := by
  by_contra hc
  push Not at hc
  let F : ℕ → Finset S12.Address := fun N => (Finset.range N).preimage Encodable.encode Encodable.encode_injective.injOn
  have hc' : ∀ N : ℕ, ∃ j ≥ N, ∃ z ∈ D j, ∀ A ∈ F N, ¬ Q A j z := fun N => by
    obtain ⟨j, hj, h1⟩ := frequently_atTop.1 (hc (F N)) N
    exact ⟨j, hj, h1⟩
  choose J hJ z hz hQ using hc'
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨A, hA⟩ := h V J ((tendsto_atTop_mono hJ tendsto_id).mono_left hV) z hz
  obtain ⟨N, h1, h2⟩ := (hA.and (hV (eventually_gt_atTop (Encodable.encode A)))).exists
  exact hQ N A (by simpa [F] using h2) h1

end one

/-- The cell of a terminal is the cell of its state. -/
theorem terminal_cell {p : PrimaryData Unit} {h i : ℕ} {m : MosaicMarks} {n a : S12.Address} {t : MosaicTime}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) {j : ℕ}
    (hs : mosaicCaller (p.finite j ()) n = finiteCaller (p.finite j ()) a) {y}
    (hy : requestState (p.finite j ()) a (requestStep (p.finite j ()) (p.scale j) (mosaicRequests h) m n t) = some y) :
    P1179.observationCell p h m i j = p.placement () j '' y.disk.cell := by
  rw [← P873.state_same hs] at hy
  unfold P1179.observationCell
  rw [P1179.pieces_get hr, Option.map_some, Option.getD_some]
  change p.placement () j '' (((mosaicState (p.finite j ()) n (requestStep (p.finite j ()) (p.scale j)
    (mosaicRequests h) m n t)).map (·.disk.cell)).getD ∅) = _
  rw [hy]
  rfl

/-- **Survivors at one sample.** -/
theorem terminal_cover {p : PrimaryData Unit} (g : Base p ()) (net : Flags p ()) (hM : SweepMesh p ()) (hE : EndMesh p ())
    (hD : ∀ a v, (p.limit ()).tree a = .inr v → ∀ u τ : ℝ≥0, u < τ → (τ : ℝ) ≤ (life v).toReal →
      ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0)
    (hB : ∀ a v, (p.limit ()).tree a = .inr v → 0 < (life v).toReal ∧
      ∀ τ : ℝ≥0, G (path v) τ ≠ 0 → (τ : ℝ) < (life v).toReal) {h : ℕ} {m : MosaicMarks}
    (hm : ∀ a v, (p.limit ()).tree a = .inr v → ∀ lo hi k, 0 ≤ ((lo:ℚ):ℝ) → lo < hi →
      G (path v) (mosaicTime m (.mark lo hi k)).toNNReal = 0 ∧ mosaicTime m (.mark lo hi k) ≠ (life v).toReal)
    (hv : P1179.EventuallyValid p h m) {i : ℕ} {n : S12.Address} {t : MosaicTime}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset S12.Address, ∀ᶠ j in atTop,
      Near ε (P1179.observationCell p h m i j) (selectedCells p h m n t F j) ∧
      Near ε (selectedCells p h m n t F j) (P1179.observationCell p h m i j) := by
  have hq : Positive (mosaicRequests h) := P1311.Legal.positive (p := p) (ω := ()) (m := m) hv
  have hV := P1311.Legal.at (p := p) (ω := ()) (m := m) hv hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have ht : ∀ᶠ j in atTop, ValidTime (p.finite j ()) (p.scale j) (mosaicRequests h) m n t := hV.mono fun j hj => hj.2.2.2.1
  by_cases h0 : t = .start
  · -- the whole caller
    subst h0
    refine ⟨{a}, ?_⟩
    filter_upwards [hf, call_ev g ha] with j h1 ⟨c, hc⟩
    have e1 : selectedCells p h m n .start {a} j = finitePrimaryCell p () j a := by
      have h2 : TerminalSelect (p.finite j ()) (p.scale j) h m n .start a := by
        rw [TerminalSelect, ite_eq_left rfl]
        exact ⟨c, h1.trans hc, hc⟩
      simp [selectedCells, selectedPool, cellUnion, Finset.filter_singleton, h2]
    rw [e1, start_cell_eq p hr j h1]
    exact ⟨fun z hz => ⟨z, hz, by rwa [dist_self]⟩, fun z hz => ⟨z, hz, by rwa [dist_self]⟩⟩
  have good : ∀ lo hi k, t = .mark lo hi k → 0 ≤ (lo:ℝ) ∧ lo < hi ∧ (lo:ℝ) < mosaicTime m t := by
    rintro lo hi k rfl
    obtain ⟨j, hj⟩ := ht.exists
    exact ⟨hj.1.1, hj.1.2.1, hj.1.2.2.1⟩
  obtain ⟨f, s, hf1, hf2⟩ := end_of g ha hf hq ht fun lo hi k e => by
    obtain ⟨h1, h2, -⟩ := good lo hi k e
    subst e
    exact (hm a v ha lo hi k h1 h2).1
  have hstate : ∀ᶠ j in atTop, ∃ y, requestState (p.finite j ()) a (f j) = some y := by
    filter_upwards [hf2, hV, hf] with j h1 h2 h3
    have h5 : (mosaicState (p.finite j ()) n (requestStep (p.finite j ()) (p.scale j) (mosaicRequests h) m n t)).isSome := h2.2.2.1
    rw [h1, P873.state_same h3] at h5
    exact Option.isSome_iff_exists.1 h5
  have hle : (s : ℝ) ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (hf1.tendsto g ha) (node_parts g.scale ha (g.node a) (g.life a v ha)).2.1 ?_
    filter_upwards [hstate, hf, (T_atTop g.scale).eventually_gt_atTop 0] with j ⟨y, hy⟩ h3 h4
    have h5 := state_length (x := p.finite j ()) (n := n) (l := f j) (by rw [P873.state_same h3, hy]; rfl)
    rw [P1374.trace_same h3] at h5
    exact (div_le_div_iff_of_pos_right h4).2 (by exact_mod_cast h5)
  -- a survivor stops before the end of the life
  have hlt : (s : ℝ) < (life v).toReal := by
    rcases hf1 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · refine hle.lt_of_ne fun h3 => ?_
      cases t with
      | start => exact h0 rfl
      | stop => obtain ⟨j, hj⟩ := ht.exists; exact hj.2.1 rfl
      | mark lo hi k =>
        obtain ⟨g1, g2, g3⟩ := good lo hi k rfl
        have g4 : (0:ℝ) ≤ mosaicTime m (.mark lo hi k) := g1.trans g3.le
        have hT := T_atTop g.scale
        have k1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := mosaicTime m (.mark lo hi k)) g4).comp hT
        have k2 := End.tendsto g ha (Or.inl ⟨h1, h2⟩)
        refine (hm a v ha lo hi k g1 g2).2 (h3 ▸ tendsto_nhds_unique k1 (k2.congr' ?_))
        filter_upwards [hf2] with j hj
        rw [← hj]
        simp only [requestStep, Function.comp]
        rw [mul_comm (F05.peelingTime (p.scale j))]
      | beforeJump i' =>
        obtain ⟨I, τ, -, k1, k2, k3⟩ := designated_limit g ha hf hq (i := i') (ht.mono fun j hj => hj.2.2 i' (Or.inl rfl))
        have k4 := (at_tendsto g ha k2).congr' (f₂ := fun j => (f j : ℝ) / T p j) (by
          filter_upwards [hf2, k3] with j hj hj'
          rw [← hj]; simp only [requestStep, hj', Option.getD_some])
        have k5 := tendsto_nhds_unique k4 (End.tendsto g ha (Or.inl ⟨h1, h2⟩))
        exact k1 (NNReal.coe_injective k5 ▸ h1)
      | afterJump i' =>
        obtain ⟨I, τ, -, k1, k2, k3⟩ := designated_limit g ha hf hq (i := i') (ht.mono fun j hj => hj.2.2 i' (Or.inr rfl))
        have k4 := (End.tendsto g ha (Or.inr ⟨k1, I, 1, le_rfl, k2, Eventually.of_forall fun j => rfl⟩)).congr'
          (f₂ := fun j => (f j : ℝ) / T p j) (by
            filter_upwards [hf2, k3] with j hj hj'
            rw [← hj]; simp only [requestStep, hj', Option.map_some, Option.getD_some])
        have k5 := tendsto_nhds_unique k4 (End.tendsto g ha (Or.inl ⟨h1, h2⟩))
        exact k1 (NNReal.coe_injective k5 ▸ h1)
    · exact (hB a v ha).2 s h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hstate
  obtain ⟨F, hF⟩ := pool_of (D := fun j => {z | ∃ y, requestState (p.finite j ()) a (f j) = some y ∧
      z ∈ p.placement () j '' y.disk.cell}) (Q := fun A j z => Hit p () a A (f j) ε j z)
    fun V J hJ z hz => survivor_hit g net hM hE ha hf (hD a v ha) hf1 hlt hε hJ (Eventually.of_forall hz)
  refine ⟨F, ?_⟩
  filter_upwards [hF, hstate, hf, hf2] with j h1 ⟨y, hy⟩ h3 h4
  rw [terminal_cell hr h3 (h4 ▸ hy)]
  constructor
  · intro z hz
    obtain ⟨A, hA, l, e, c, q1, q2, q3, q4, w, hw, hd⟩ := h1 z ⟨y, hy, hz⟩
    refine ⟨_, mem_iUnion₂.2 ⟨A, Finset.mem_filter.2 ⟨hA, ?_⟩, ?_⟩, hd⟩
    · rw [TerminalSelect, ite_eq_right h0]
      exact ⟨l, e, c, h4 ▸ q1, by rwa [P1374.trace_same h3], h3.trans q3, q4⟩
    · rw [kid_cell q4]
      exact mem_image_of_mem _ hw
  · intro z hz
    refine ⟨z, ?_, by rwa [dist_self]⟩
    obtain ⟨A, hA, hz⟩ := mem_iUnion₂.1 hz
    have hA := (Finset.mem_filter.1 hA).2
    rw [TerminalSelect, ite_eq_right h0] at hA
    obtain ⟨l, e, c, q1, q2, -, q4⟩ := hA
    rw [kid_cell q4] at hz
    rw [h4] at q1
    rw [P1374.trace_same h3] at q2
    obtain ⟨w, -, h5, h6⟩ := child_sub h3 q1 hy q2
    exact image_mono (h5.trans h6) hz

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
  {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
  {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit}

/-- The life of a node is positive, all jumps are before its end, and a mark outside of the exceptional set is not the end. -/
theorem life_facts (h0 : Φ.start = none) (hq : P1376.Typical Φ q) (hS : P660.Seen Φ P x q e H L) {A v}
    (hv : L.tree A = .inr v) : (0 < (life v).toReal ∧ ∀ τ : ℝ≥0, G (path v) τ ≠ 0 → (τ : ℝ) < (life v).toReal) ∧
      (life v).toReal ∈ P1179.exceptionalTimes Φ q := by
  obtain ⟨n, d, rfl⟩ := node_of h0 hq hS hv
  set s := (P661.sideOf A).1
  set a := (P661.sideOf A).2
  have hreg := (hq.pair s).1.regular a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hS.2.2.1 (P660.size_pos (hq.pair s).2.1 a [])
  have hlife : (life (P661.nodeLim Φ n q.1 d (q.2 s) a)).toReal = q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal :=
    ENNReal.toReal_ofReal (mul_nonneg hL.le ENNReal.toReal_nonneg)
  rw [hlife]
  refine ⟨⟨mul_pos hL (ENNReal.toReal_pos hreg.1.ne' hreg.2.1.ne), fun τ hτ => ?_⟩,
    Or.inr (mem_iUnion₂.2 ⟨s, a, Or.inl rfl⟩)⟩
  obtain ⟨k, b, hk⟩ := P1379.jump_of_ne hreg hτ
  have hJ : IsJump _ _ := ((P142.isJumpEnumeration.2 _).1 _).2 ⟨k, hk⟩
  have h1 := hJ.2.1
  rw [← ENNReal.coe_toNNReal hreg.2.1.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul,
    Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL] at h1
  exact h1

end fan

/-- **Finite covers of the survivors.** -/
theorem Gap3_of : CriticalFK.P1375.Gap3 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [P1376.typical_ae hΦ] with q hq
  intro P x e H L hS hE hR h
  filter_upwards [P1179.marks_avoid_nodes Φ q] with m hm hv i n t hr ε hε
  obtain ⟨m1, m2, -⟩ := P1179.one_mesh_iff.1 hE
  refine terminal_cover (base_of h0 hq hS hE hR) (fun ε hε => (hS.2.2.2.2.1 ε hε).1) m1 m2
    (fun a v ha u τ h1 h2 => dense_jumps h0 hq hS ha h1 h2) (fun a v ha => (life_facts h0 hq hS ha).1)
    (fun a v ha lo hi k hlo hlt => ?_) hv hr hε
  obtain ⟨h1, -, h2⟩ := hm lo hi k hlt
  refine ⟨quiet h0 hq hS ha ?_, fun h3 => h2 (h3 ▸ (life_facts h0 hq hS ha).2)⟩
  rwa [Real.coe_toNNReal _ (hlo.trans h1.le)]

end CriticalFK.P1484
#print axioms CriticalFK.P1484.Gap3_of
