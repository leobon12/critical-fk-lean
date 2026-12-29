import CriticalFK.P1661Limit
import CriticalFK.P1661Tight
import Mathlib.Probability.ProductMeasure

/-! P1661: `P1661.RoutesTight`, the repaired `P967.Gap1`. The laws of all paths from splits which are not pinched form a
relatively compact set: a sequence of them has a subsequence with constant scale and split, or with converging
starts (`route_converges`), or with starts of vanishing perimeter (`small_converges`). By completeness of J1 the set is
tight. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1661
open F14 S08 GMCTilings

def zeroPath : S12.SidePath := ⟨fun _ => WithLp.toLp 2 ![0,0], IsCadlag.const⟩

theorem perimeter_eq (c : SideLengths) : (c.perimeter:ℝ) = c.left + c.right + 2 := by
  simp [SideLengths.perimeter]

/-- A path which is not near zero returns from its small start. -/
theorem small_or_dip {P δ ε : ℝ} (hP : 1 < P) (hε : 0 < ε) {b : SideLengths} (hb : (b.perimeter:ℝ) ≤ δ * P) {s : PeelingSequence}
    (hs : ∀ i, ∃ c, runLengths b ((S48.stopWord s).take i) = some c) :
    Dip P δ ε b (S48.stopWord s) ∨ ∀ t, dist (route P b s t) (zeroPath t) ≤ 4 * ε := by
  by_cases h : Dip P δ ε b (S48.stopWord s)
  · exact .inl h
  refine .inr fun t => ?_
  have hP0 : 0 < P := by linarith
  choose c hc using hs
  have e : route P b s = P661.sidesPath P c := by
    simp only [route, P967.routePath, hc, Option.getD_some]
  rw [e, P661.sidesPath_apply hP]
  refine (P661.dist_vec _ _ 0 0).trans ?_
  set j := ⌊t / P163.clockMesh P⌋₊
  have h1 : ((c j).perimeter:ℝ) < ε * P := by
    by_contra hcon
    exact h ⟨0, j, b, c j, Nat.zero_le _, by simp [runLengths], hc j, hb, not_lt.1 hcon⟩
  rw [perimeter_eq] at h1
  have h2 : ((c j).left:ℝ) / P + (c j).right / P ≤ ε := by
    rw [← add_div, div_le_iff₀ hP0]; linarith
  rw [sub_zero, sub_zero, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

/-- Starts of vanishing perimeter: the path tends to zero. -/
theorem small_converges {P : ℕ → ℝ} {b : ℕ → SideLengths} (hP : ∀ n, 1 < P n)
    (hb : Tendsto (fun n => ((b n).perimeter:ℝ) / P n) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure S12.SidePath, Tendsto (fun n => routeLaw (P n) (b n)) atTop (𝓝 ν) := by
  let Q : Measure (ℕ → PeelingSequence) := Measure.infinitePi fun n => peelingSequenceLaw (b n)
  have hm : ∀ n, Measurable fun x : ℕ → PeelingSequence => x n := measurable_pi_apply
  have hW : ∀ n, Q.map (fun x => x n) = peelingSequenceLaw (b n) := fun n =>
    Measure.infinitePi_map_eval (fun n => peelingSequenceLaw (b n)) n
  let X : ℕ → (ℕ → PeelingSequence) → S12.SidePath := fun n x => route (P n) (b n) (x n)
  have hX : ∀ n, Measurable (X n) := fun n => (measurable_route _ _).comp (hm n)
  obtain ⟨C, hC, hdip⟩ := dip_mass
  have hmeas : TendstoInMeasure Q X atTop fun _ => zeroPath := by
    intro ε hε
    refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
    obtain ⟨m, hm'⟩ := close_edist zeroPath hε
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * (δ / (1/2)^m)^2)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun δ : ℝ => ENNReal.ofReal (C * (δ / (1/2)^m)^2) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h3
    obtain ⟨δ, h2, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 θ hθ).and self_mem_nhdsWithin).exists
    have hδ : 0 < δ := hδ
    filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn
    have hP0 : 0 < P n := by linarith [hP n]
    have hbn : ((b n).perimeter:ℝ) ≤ δ * P n := ((div_lt_iff₀ hP0).1 hn).le
    refine le_trans ?_ ((hdip (P n) δ ((1/2)^m) hP0 hδ (by positivity) (b n)).trans h2)
    rw [← hW n, Measure.map_apply (hm n) (measurable_dip _ _ _ _)]
    have h3 : ∀ᵐ x ∂Q, ∀ i, ∃ c, runLengths (b n) ((S48.stopWord (x n)).take i) = some c :=
      ae_of_ae_map (hm n).aemeasurable (by rw [hW n]; exact admissible_word (b n))
    refine measure_mono_ae ?_
    filter_upwards [h3] with x hx hxε
    rcases small_or_dip (hP n) (ε := (1/2)^m) (by positivity) hbn hx with h | h
    · exact h
    · refine absurd (hm' m le_rfl (X n x) ⟨OrderIso.refl _, fun t => ?_, h⟩) (not_lt.2 hxε)
      simp
  have hd := (hmeas.tendstoInDistribution fun n => (hX n).aemeasurable).tendsto
  refine ⟨_, hd.congr fun n => Subtype.ext ?_⟩
  change Q.map (X n) = (peelingSequenceLaw (b n)).map (route (P n) (b n))
  rw [← hW n, Measure.map_map (measurable_route _ _) (hm n)]
  rfl

theorem finite_splits (N : ℝ) : {b : SideLengths | (b.perimeter:ℝ) ≤ N}.Finite := by
  refine (((finite_Iic ⌊N⌋₊).prod (finite_Iic ⌊N⌋₊)).image fun p : ℕ × ℕ => (⟨p.1,p.2⟩ : SideLengths)).subset ?_
  intro b hb
  have hb : (b.perimeter:ℝ) ≤ N := hb
  rw [perimeter_eq] at hb
  have h1 : (0:ℝ) ≤ b.left := by positivity
  have h2 : (0:ℝ) ≤ b.right := by positivity
  exact ⟨(b.left,b.right), ⟨Nat.le_floor (by linarith), Nat.le_floor (by linarith)⟩, rfl⟩

/-- Sequences whose scale tends to infinity. -/
theorem subsequence_far {P : ℕ → ℝ} {b : ℕ → SideLengths} {K : ℝ} {L : ℕ} (hP1 : ∀ n, 1 < P n)
    (hP : Tendsto P atTop atTop) (hK : ∀ n, ((b n).perimeter:ℝ) ≤ K * P n)
    (hL : ∀ n s, (b n).perimeter ≤ L * ((b n).get s + 1)) :
    ∃ ν : ProbabilityMeasure S12.SidePath, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => routeLaw (P (φ n)) (b (φ n))) atTop (𝓝 ν) := by
  have hP0 : ∀ n, 0 < P n := fun n => by linarith [hP1 n]
  have hmem : ∀ n, (((b n).left:ℝ) / P n, ((b n).right:ℝ) / P n) ∈ Icc (0:ℝ) K ×ˢ Icc (0:ℝ) K := fun n => by
    have h := hK n
    rw [perimeter_eq] at h
    have h1 : (0:ℝ) ≤ (b n).left := by positivity
    have h2 : (0:ℝ) ≤ (b n).right := by positivity
    have := hP0 n
    exact ⟨⟨by positivity, by rw [div_le_iff₀ this]; linarith⟩, ⟨by positivity, by rw [div_le_iff₀ this]; linarith⟩⟩
  obtain ⟨⟨x, y⟩, hxy, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  have hPφ := hP.comp hφ.tendsto_atTop
  have hx : Tendsto (fun n => ((b (φ n)).left:ℝ) / P (φ n)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have hy : Tendsto (fun n => ((b (φ n)).right:ℝ) / P (φ n)) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
  have h0 : ∀ a : ℝ, Tendsto (fun n => a / P (φ n)) atTop (𝓝 0) := fun a => hPφ.const_div_atTop a
  have hp : Tendsto (fun n => ((b (φ n)).perimeter:ℝ) / P (φ n)) atTop (𝓝 (x+y)) := by
    have h := (hx.add hy).add (h0 2)
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [perimeter_eq]; ring
  have side : ∀ (s : Side) (u : ℝ), Tendsto (fun n => ((b (φ n)).get s:ℝ) / P (φ n)) atTop (𝓝 u) → x + y ≤ L * u := by
    intro s u hu
    have h := (hu.add (h0 1)).const_mul (L:ℝ)
    rw [add_zero] at h
    refine le_of_tendsto_of_tendsto' hp h fun n => ?_
    have h1 : ((b (φ n)).perimeter:ℝ) ≤ L * ((b (φ n)).get s + 1) := by exact_mod_cast hL (φ n) s
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (hP0 _).le
  have sx := side .left x hx
  have sy := side .right y hy
  have x0 : 0 ≤ x := hxy.1.1
  have y0 : 0 ≤ y := hxy.2.1
  by_cases h : 0 < x ∧ 0 < y
  · obtain ⟨ν, hν⟩ := route_converges (P := P ∘ φ) (b := b ∘ φ) (z := (x,y))
      ⟨fun n => hP1 _, hPφ, h.1, h.2, hx, hy⟩
    exact ⟨ν, φ, hφ, hν⟩
  · have e : x + y = 0 := by
      rcases not_and_or.1 h with h | h
      · have : x = 0 := le_antisymm (not_lt.1 h) x0
        rw [this, mul_zero] at sx; linarith
      · have : y = 0 := le_antisymm (not_lt.1 h) y0
        rw [this, mul_zero] at sy; linarith
    rw [e] at hp
    obtain ⟨ν, hν⟩ := small_converges (P := P ∘ φ) (b := b ∘ φ) (fun n => hP1 _) hp
    exact ⟨ν, φ, hφ, hν⟩

/-- **The repaired Gap1.** -/
theorem RoutesTight_of : CriticalFK.P1661.RoutesTight := by
  intro P hP0 hP K L η hη
  let F : Set (ProbabilityMeasure S12.SidePath) := {μ | ∃ (j : ℕ) (b : SideLengths), 1 < P j ∧
    (b.perimeter:ℝ) ≤ K * P j ∧ (∀ s, b.perimeter ≤ L * (b.get s + 1)) ∧ μ = routeLaw (P j) b}
  have hF : IsCompact (closure F) := by
    refine compact_closure fun u hu => ?_
    choose j b h1 hK hL he using hu
    by_cases hfr : ∃ p : ℕ × SideLengths, ∃ᶠ n in atTop, (j n,b n) = p
    · obtain ⟨p, hp⟩ := hfr
      obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hp
      refine ⟨routeLaw (P p.1) p.2, φ, hφ, tendsto_const_nhds.congr fun n => ?_⟩
      rw [Function.comp_apply, he, ← h n]
    · push Not at hfr
      have hj : Tendsto j atTop atTop := by
        refine tendsto_atTop.2 fun m => ?_
        have hfin : (⋃ i ∈ Iio m, (fun b => (i,b)) '' {b : SideLengths | (b.perimeter:ℝ) ≤ K * P i}).Finite :=
          (finite_Iio m).biUnion fun i _ => (finite_splits _).image _
        filter_upwards [(eventually_all_finite hfin).2 fun p _ => hfr p] with n hn
        by_contra hcon
        exact hn _ (mem_iUnion₂.2 ⟨j n, not_le.1 hcon, b n, hK n, rfl⟩) rfl
      obtain ⟨ν, φ, hφ, h⟩ := subsequence_far (P := P ∘ j) (b := b) h1 (hP.comp hj) hK hL
      exact ⟨ν, φ, hφ, h.congr fun n => (he (φ n)).symm⟩
  obtain ⟨S, hS, h⟩ := tight_of_compact hF hη
  refine ⟨S, hS, ?_⟩
  filter_upwards [hP.eventually_gt_atTop 1] with j hj b hb hL
  have h1 := h (routeLaw (P j) b) ⟨j, b, hj, hb, hL, rfl⟩
  change (peelingSequenceLaw b).map (route (P j) b) Sᶜ ≤ η at h1
  rwa [Measure.map_apply (measurable_route _ _) hS.measurableSet.compl] at h1

end CriticalFK.P1661
#print axioms CriticalFK.P1661.RoutesTight_of
