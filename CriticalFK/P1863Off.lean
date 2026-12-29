import CriticalFK.P1863Start

/-! P1863, part 7: a fresh caller does not start where it was touched. The root point and the points where children of another caller
are touched do not depend on the source of the caller n, which is drawn by length. A caller is no child of its own branch, since a child is not
the whole disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1863
open I01 P704 K13 P1832
open S04 (boundaryCircle lengthTurn CircleLength)
open S07 (CutSample cutReadout branchPath)

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- The source of n is at the point z of the sphere with probability 0. -/
def Free (n : ℕ) (d : Base) (z : Sph) : Prop :=
  P227.endpointLaw 0 (rim (withBase d) n) {x | (quantum (withBase d) n).embed x.1 = z} = 0

theorem measurable_embed (n : ℕ) : Measurable fun p : Base × ℂ => (quantum (withBase p.1) n).embed p.2 :=
  P227.measurable_chart_embed.comp (((quantum_measurable n).comp measurable_fst).prodMk measurable_snd)

theorem measurable_free (n : ℕ) : MeasurableSet {p : Base × Sph | Free n p.1 p.2} := by
  let κ : Kernel (Base × Sph) S11.CallerEndpoints :=
    ⟨fun p => P227.endpointLaw 0 (rim (withBase p.1) n), P227.measurable_endpointLaw 0 ((rim_measurable n).comp measurable_fst)⟩
  have : IsMarkovKernel κ := ⟨fun D => P227.endpointLaw_prob 0 _⟩
  have hS : MeasurableSet {w : (Base × Sph) × S11.CallerEndpoints | (quantum (withBase w.1.1) n).embed w.2.1 = w.1.2} :=
    measurableSet_eq_fun ((measurable_embed n).comp (measurable_fst.fst.prodMk measurable_snd.fst)) measurable_fst.snd
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ) hS) (measurableSet_singleton 0)

/-- **The source avoids every point which does not depend on it.** -/
theorem ae_off (hq : IsExploration q Λ) (n : ℕ) {Z : Data → Sph} (hZ : Measurable Z)
    (hi : ∀ (d : Base) (e : ℕ → S11.CallerEndpoints) (ρ : Sph) x, Z ((d,Function.update e n x),ρ) = Z ((d,e),ρ)) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), Free n r.2.1.1 (Z r.2) → (quantum r.2.1 n).embed (source r.2.1 n) ≠ Z r.2 := by
  let N : Set Data := {D | Free n D.1.1 (Z D) ∧ (quantum (withBase D.1.1) n).embed (D.1.2 n).1 = Z D}
  have hN : MeasurableSet N := ((measurable_fst.fst.prodMk hZ) (measurable_free n)).inter
    (measurableSet_eq_fun ((measurable_embed n).comp (measurable_fst.fst.prodMk ((measurable_pi_apply n).comp measurable_fst.snd).fst)) hZ)
  refine (ae_avoid hq n hN fun d e ρ => ?_).mono fun r hr hf he => hr ⟨hf,he⟩
  by_cases hb : Free n d (Z ((d,e),ρ))
  · refine measure_mono_null (fun x hx => ?_) hb
    have h1 : (quantum (withBase d) n).embed (Function.update e n x n).1 = Z ((d,Function.update e n x),ρ) := hx.2
    rw [Function.update_self, hi] at h1
    exact h1
  · refine measure_mono_null (fun x hx => hb ?_) measure_empty
    have h1 : Free n d (Z ((d,Function.update e n x),ρ)) := hx.1
    rwa [hi] at h1

theorem free_of {r : Tour} (h : GoodTour r) {n : ℕ} (m : Met r.2.1 n) (z : Sph) : Free n r.2.1.1 z := by
  have g := (h.charts.disks n m)
  have hs : S11.seedLaw 0 (rim r.2.1 n) = S11.lengthSampling (rim r.2.1 n) := by
    unfold S11.seedLaw; exact ite_eq_left ⟨g.pos, measure_lt_top ((quantum r.2.1 n).disk.2.2 : Measure ℂ) _⟩
  have h0 : ∀ {B : Set ℂ}, rim r.2.1 n B = 0 → S11.seedLaw 0 (rim r.2.1 n) B = 0 := fun hB => by
    rw [hs, S11.lengthSampling, Measure.smul_apply, hB, smul_zero]
  have h1 : S11.seedLaw 0 (rim r.2.1 n) {x | (quantum r.2.1 n).embed x = z} = 0 := by
    refine h0 ?_
    by_cases hx : ∃ x ∈ boundaryCircle, (quantum r.2.1 n).embed x = z
    · obtain ⟨x, hx, rfl⟩ := hx
      refine measure_mono_null (t := {x} ∪ boundaryCircleᶜ) (fun y hy => ?_) (measure_union_null (g.rim.2.1 x) g.rim.1)
      by_cases hc : y ∈ boundaryCircle
      · exact Or.inl (embed_inj h.charts m (circle_closed hc) (circle_closed hx) hy)
      · exact Or.inr hc
    · exact measure_mono_null (fun y hy hc => hx ⟨y, hc, hy⟩) g.rim.1
  have hp : IsProbabilityMeasure (S11.densePoolLaw 0 (rim r.2.1 n)) := by unfold S11.densePoolLaw; infer_instance
  have h2 := (Measure.quasiMeasurePreserving_fst (μ := S11.seedLaw 0 (rim r.2.1 n)) (ν := S11.densePoolLaw 0 (rim r.2.1 n))).preimage_null h1
  exact h2

/-- What `Off` needs: the sources avoid the root point and the points where the children of other callers are touched. -/
structure Apart (r : Tour) : Prop where
  root : ∀ n, Met r.2.1 n → (quantum r.2.1 n).embed (source r.2.1 n) ≠ r.2.2
  other : ∀ n m k i, m ≠ n → Met r.2.1 n → Met r.2.1 m →
    (quantum r.2.1 n).embed (source r.2.1 n) ≠ (quantum r.2.1 m).embed (birthPoint (seen r.2.1 m k) i)

/-- Birth points of good cuts are measurable. -/
theorem exists_birth (h5 : S44.P5_3) (i : ℕ) : ∃ T : CutSample → ℂ, Measurable T ∧
    ∃ G : Set S05.Geometry, S44.critLaw Gᶜ = 0 ∧ ∀ c, P112.Marks c.1 → c.2 ∈ G → T c = birthPoint c i := by
  let N := toMeasurable S44.critLaw {g | ¬ P106.Gen g}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : S44.critLaw N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 (S44.critLaw_gen (P474.critMap_exists_of h5))
  let X : Set CutSample := {c | P112.Marks c.1 ∧ c.2 ∉ N}
  have hX : MeasurableSet X := (measurable_fst P474.measurableSet_marks).inter (measurable_snd hN.compl)
  let R : P463.Smp X := ⟨fun x => x.1.1, fun x => x.1.2, measurable_fst.comp measurable_subtype_coe, measurable_snd.comp measurable_subtype_coe,
    fun x => x.2.1, fun x => by by_contra hn; exact x.2.2 (subset_toMeasurable _ _ hn)⟩
  have hT : Measurable fun x : X => R.T x (R.ct i x) := R.T_meas (R.ct_meas i)
  refine ⟨fun c => if h : c ∈ X then R.T ⟨c,h⟩ (R.ct i ⟨c,h⟩) else 0, Measurable.dite hT measurable_const hX, Nᶜ, by rwa [compl_compl], fun c a b => ?_⟩
  exact dite_eq_left (show c ∈ X from ⟨a, b⟩)

theorem ae_apart (h5 : S44.P5_3) (hq : IsExploration q Λ) (hg : ∀ᵐ r ∂(Λ ⊗ₘ q), GoodTour r) : ∀ᵐ r ∂(Λ ⊗ₘ q), Apart r := by
  have hr : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Free n r.2.1.1 r.2.2 → (quantum r.2.1 n).embed (source r.2.1 n) ≠ r.2.2 :=
    ae_all_iff.2 fun n => ae_off hq n (Z := fun D => D.2) measurable_snd fun d e ρ x => rfl
  have ho : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n m k i, m ≠ n → GoodTour r → Met r.2.1 n → Met r.2.1 m →
      (quantum r.2.1 n).embed (source r.2.1 n) ≠ (quantum r.2.1 m).embed (birthPoint (seen r.2.1 m k) i) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun k => ae_all_iff.2 fun i => ?_
    by_cases hmn : m = n
    · exact ae_of_all _ fun r h => absurd hmn h
    obtain ⟨T, mT, G, hG, hT⟩ := exists_birth h5 i
    have hp : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → (∀ᵐ l ∂ρ, 0 < l) → ∀ᵐ c ∂cutsOf ρ, c.2 ∈ G := fun ρ _ _ => by
      have := S44.critLaw_prob
      exact Measure.quasiMeasurePreserving_snd.ae hG
    obtain ⟨Y, mY, hY⟩ := exists_version hq m k hp
    have mZ : Measurable fun D : Data => (quantum (withBase D.1.1) m).embed (T (Y (D.1.1,D.1.2 m))) :=
      (measurable_embed m).comp (measurable_fst.fst.prodMk (mT.comp (mY.comp (measurable_fst.fst.prodMk ((measurable_pi_apply m).comp measurable_fst.snd)))))
    have h := ae_off hq n mZ fun d e ρ x => by
      show (quantum (withBase d) m).embed (T (Y (d,Function.update e n x m))) = _
      rw [Function.update_of_ne hmn]
    filter_upwards [h, hY] with r a b _ g mn mm
    obtain ⟨b1, b2⟩ := b mm
    have e : T (Y (r.2.1.1,r.2.1.2 m)) = birthPoint (seen r.2.1 m k) i := by rw [← b1]; exact hT _ (g.fair m k mm).marks b2
    have h1 := a (free_of g mn _)
    rw [e] at h1
    exact h1
  filter_upwards [hr, ho, hg] with r a b g using ⟨fun n m => a n (free_of g m _), fun n m k i h => b n m k i h g⟩

theorem component_spec {b : S07.CriticalBranch} {t : ℝ≥0} {a : S07.Side} {c : S05.PinchDisk S05.D} (h : S07.jumpComponent b t a = some c) :
    ∃ i, b.exploration.offspring i = some c ∧ c.time = t := by
  unfold S07.jumpComponent at h
  split_ifs at h with hx
  obtain ⟨c', h1, h2, -⟩ := Nat.find_spec hx
  obtain rfl : c' = c := Option.some.inj (h1.symm.trans h)
  exact ⟨_, h1, h2⟩

/-- A caller touched where it is born from the caller m does not start there. -/
theorem enters_apart {r : Tour} (g : GoodTour r) (a : Apart r) {m k n : ℕ} (hm : Met r.2.1 m) {t : ℝ≥0} {s : S07.Side}
    {c : S05.PinchDisk S05.D} (hc : S07.jumpComponent (branchOf r.2.1 m k) t s = some c) {b : Bool}
    (hn : Names r.2.1 ((quantum r.2.1 m).embed '' (c.chart '' Metric.ball 0 1)) b n) :
    Met r.2.1 n ∧ (quantum r.2.1 n).embed (source r.2.1 n) ≠
      (quantum r.2.1 m).embed ((branchOf r.2.1 m k).exploration.geometry.trunk t) := by
  obtain ⟨⟨mn, -, hR⟩, -⟩ := hn
  obtain ⟨i, hi, rfl⟩ := component_spec hc
  obtain ⟨p1, p2, p3⟩ := (g.fair m k hm).cut.point i c hi
  have e : (branchOf r.2.1 m k).exploration.geometry.trunk c.time = birthPoint (seen r.2.1 m k) i := p1
  refine ⟨mn, ?_⟩
  rw [e]
  by_cases hmn : m = n
  · subst hmn
    refine absurd ?_ p3
    have hR' : (quantum r.2.1 m).embed '' (c.chart '' Metric.ball 0 1) = (quantum r.2.1 m).embed '' Metric.ball 0 1 := hR.symm
    exact ((embed_inj g.charts hm).image_eq_image_iff (p2.trans Metric.ball_subset_closedBall) Metric.ball_subset_closedBall).1 hR'
  · exact a.other n m k i hmn mn hm

theorem off_of {r : Tour} (g : GoodTour r) (a : Apart r) : Off r := by
  intro V hV
  have key : ∀ x, Met r.2.1 (V x).caller ∧ ((V x).fresh = true → (V x).touch ∈ boundaryCircle ∧
      (quantum r.2.1 (V x).caller).embed (source r.2.1 (V x).caller) ≠ (quantum r.2.1 (V x).caller).embed (V x).touch) := by
    have enter : ∀ {W : Visit} {n p u z}, W.Enters r.2.1 n p u z → Met r.2.1 n → (quantum r.2.1 n).embed (source r.2.1 n) ≠ z →
        Met r.2.1 W.caller ∧ (W.fresh = true → W.touch ∈ boundaryCircle ∧
          (quantum r.2.1 W.caller).embed (source r.2.1 W.caller) ≠ (quantum r.2.1 W.caller).embed W.touch) := by
      intro W n p u z E mn hz
      have ht := E.touch
      obtain rfl := E.caller
      exact ⟨mn, fun _ => ⟨E.circle, by rw [ht]; exact hz⟩⟩
    refine address_cases _ ?_ ?_ fun x i ih => ?_
    · exact enter hV.blue (hV.roots true).1 (a.root _ (hV.roots true).1)
    · exact enter hV.red (hV.roots false).1 (a.root _ (hV.roots false).1)
    · obtain ⟨j, -, c, hc, hW⟩ := hV.children x i
      dsimp only at hW
      split_ifs at hW with h1 h2
      · obtain ⟨n, hn, E⟩ := hW
        obtain ⟨b1, b2⟩ := enters_apart g a ih.1 hc hn
        exact enter E b1 b2
      · rw [hW]; exact ⟨ih.1, fun h => absurd h (by simp)⟩
      · obtain ⟨n, hn, E⟩ := hW
        obtain ⟨b1, b2⟩ := enters_apart g a ih.1 hc hn
        exact enter E b1 b2
  intro x hx h0
  obtain ⟨m, h⟩ := key x
  obtain ⟨ht, hne⟩ := h hx
  obtain ⟨s, hs, H⟩ := g.length m
  unfold Visit.sourceNumber at h0
  rw [ite_eq_left hx] at h0
  exact hne (congrArg _ (turn_inj hs H ht (g.source_mem m) ht (h0.trans (turn_self hs H ht).symm)))

end CriticalFK.P1863
