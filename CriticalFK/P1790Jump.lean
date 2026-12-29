import CriticalFK.P1695Spot
import CriticalFK.P1696Rank

/-! P1790: the jump of the route of a node, both sides at once, is the limit of the steps of the finite routes at this jump. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1790
open S08 I01 P1153 P1159 P1163 P560 P1695

/-- The two side lengths in the unit P. -/
def vec (P : ℝ) (b : SideLengths) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(b.left : ℝ) / P, (b.right : ℝ) / P]

/-- A jump of size L on the side s. -/
def on (s : F14.Side) (L : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![if s = .left then L else 0, if s = .right then L else 0]

theorem on_dist (s : F14.Side) (L L' : ℝ) : dist (on s L) (on s L') = |L - L'| := by
  rw [EuclideanSpace.dist_eq]
  cases s <;> simp [on, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem left_tendsto (X : S12.SidePath) (τ : ℝ≥0) : Tendsto X (𝓝[<] τ) (𝓝 (Function.leftLim (fun r => X r) τ)) :=
  tendsto_leftLim_of_tendsto (X.cadlag.tendsto_nhdsLT τ)

/-- The jump of a finite route at the end of a step. -/
theorem sides_leap {P : ℝ} (hP : 1 < P) (c : ℕ → SideLengths) {i : ℕ} {θ : ℝ≥0} (h : (θ : ℝ) = (i + 1) / F05.peelingTime P) :
    leap (P661.sidesPath P c) θ = vec P (c (i + 1)) - vec P (c i) := by
  have hm := P163.clockMesh_pos hP
  have hT := P163.clock_pos hP
  have hmT : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  have hθ : 0 < θ := by rw [← NNReal.coe_pos, h]; positivity
  have hd : θ / P163.clockMesh P = (i : ℝ≥0) + 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_div, hmT, h]; push_cast; field_simp
  have h1 : P661.sidesPath P c θ = vec P (c (i + 1)) := by
    rw [P661.sidesPath_apply hP, hd, show ⌊(i : ℝ≥0) + 1⌋₊ = i + 1 by exact_mod_cast Nat.floor_natCast (R := ℝ≥0) (i + 1)]; rfl
  have h2 : Function.leftLim (fun r => P661.sidesPath P c r) θ = vec P (c i) := by
    refine left_lim _ hθ (tendsto_const_nhds.congr' ?_)
    have h3 : (i : ℝ≥0) * P163.clockMesh P < θ := by rw [← lt_div_iff₀ hm, hd]; exact lt_add_one _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3), self_mem_nhdsWithin] with u hu hlt
    have h4 : ⌊u / P163.clockMesh P⌋₊ = i := by
      rw [Nat.floor_eq_iff zero_le]
      exact ⟨(le_div_iff₀ hm).2 (le_of_lt hu), by rw [← hd]; exact (div_lt_div_iff_of_pos_right hm).2 hlt⟩
    rw [P661.sidesPath_apply hP, h4]; rfl
  rw [leap, h1, h2]

/-- J1 closeness carries jumps to jumps. -/
theorem leap_near {x z : S12.SidePath} {l : ℝ≥0 ≃o ℝ≥0} {K : ℝ≥0} {ε : ℝ} (h : ∀ t ≤ K, dist (z (l t)) (x t) ≤ ε) {τ : ℝ≥0} (h0 : 0 < τ)
    (hτ : τ ≤ K) : dist (leap z (l τ)) (leap x τ) ≤ 2 * ε := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hl : Tendsto l (𝓝[<] τ) (𝓝[<] (l τ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(l.continuous.tendsto τ).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu => l.strictMono hu⟩
  have h1 : dist (Function.leftLim (fun r => z r) (l τ)) (Function.leftLim (fun r => x r) τ) ≤ ε := by
    refine le_of_tendsto (((left_tendsto z (l τ)).comp hl).dist (left_tendsto x τ)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h u ((le_of_lt hu).trans hτ)
  unfold leap
  exact (dist_sub_sub_le _ _ _ _).trans (by linarith [h τ hτ])

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}

/-- **The jump of the limit route is the limit of the steps.** -/
theorem leap_limit (g : P1374.Base (seqData P x t H) ()) {a : S12.Address} {v} (hv : t a = .inr v) {I : ℕ → ℕ} {τ : ℝ≥0}
    (h0 : G (path v) τ ≠ 0) (hlast : (τ : ℝ) < (life v).toReal) (hI : P1374.At (seqData P x t H) () a v I τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ ca, finiteCaller (x j) a = some ca → ∀ e, (requestTrace (x j) a)[I j]? = some e →
      dist (vec (P j) (P661.callerSides (x j).2.1 ca (I j + 1)) - vec (P j) (P661.callerSides (x j).2.1 ca (I j))) (leap (path v) τ) ≤ ε := by
  have hP : Tendsto P atTop atTop := g.scale
  have hg : 0 < |G (path v) τ| := abs_pos.2 h0
  obtain ⟨δ₀, hδ₀, iso⟩ := P1374.isolate v τ (half_pos hg)
  set δ : ℝ := min (ε / 2) (min (|G (path v) τ| / 16) (min (δ₀ / 2) (1 / 4))) with hδd
  have hδ : 0 < δ := by positivity
  have e1 : δ ≤ ε / 2 := min_le_left _ _
  have e2 : δ ≤ |G (path v) τ| / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : δ ≤ δ₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : δ ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTT := P1153.T_atTop (p := seqData P x t H) g.scale
  have hn := (node_parts (p := seqData P x t H) (ω := ()) g.scale hv (g.node a) (g.life a v hv)).2.2 δ hδ (P1374.top v)
  have i1 : ∀ᶠ j in atTop, 1 / F05.peelingTime (P j) < δ := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hTT).eventually_lt_const hδ
  have i2 : ∀ᶠ j in atTop, 4 / P j < δ := ((tendsto_const_nhds (x := (4:ℝ))).div_atTop hP).eventually_lt_const hδ
  filter_upwards [hn, P1374.At.size g (a := a) (v := v) hv hI hδ, P1374.At.near g (a := a) (v := v) hv hI hδ, i1, i2,
    g.ring a δ hδ, hP.eventually_gt_atTop 1] with j h1 h2 h3 h4 h5 h6 h7 ca hca e he
  obtain ⟨l, l1, l2⟩ := h1 ca hca
  have h2 : abs ((stepSize e.step : ℝ) / P j - |G (path v) τ|) ≤ δ := h2 e he
  have h3 : |(I j : ℝ) / F05.peelingTime (P j) - τ| ≤ δ := h3
  have l2 : ∀ t ≤ P1374.top v, dist (P661.sidesPath (P j) (P661.callerSides (x j).2.1 ca) (l t)) (path v t) ≤ δ := l2
  have hT := P163.clock_pos h7
  have hP0 : 0 < P j := by linarith
  have htr : requestTrace (x j) a = callerTrace (x j).2.1 ca := by simp [requestTrace, hca]
  let θ₀ : ℝ≥0 := ⟨(I j + 1) / F05.peelingTime (P j), by positivity⟩
  set θ := l.symm θ₀ with hθd
  have hlθ : l θ = θ₀ := l.apply_symm_apply _
  have hθ0 : (l θ : ℝ) = (I j + 1) / F05.peelingTime (P j) := by rw [hlθ]; rfl
  have hpos : 0 < θ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have h8 : l 0 = 0 := l.map_bot
    rw [h, h8] at hθ0
    have : (0:ℝ) < (I j + 1) / F05.peelingTime (P j) := by positivity
    rw [← hθ0] at this; exact absurd this (lt_irrefl _)
  have hnear : |(θ : ℝ) - τ| ≤ 3 * δ := by
    have a1 := abs_le.1 (l1 θ)
    have a2 := abs_le.1 h3
    rw [hθ0, add_div] at a1
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, show 0 < 1 / F05.peelingTime (P j) by positivity]
  have htop : θ ≤ P1374.top v := by
    rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]
    linarith [(abs_le.1 hnear).2]
  have hG : |G (P661.sidesPath (P j) (P661.callerSides (x j).2.1 ca)) (l θ) - G (path v) θ| ≤ 4 * δ := jump_near hδ.le l2 htop
  have hGf : G (P661.sidesPath (P j) (P661.callerSides (x j).2.1 ca)) (l θ) =
      sum (P j) (P661.callerSides (x j).2.1 ca) (I j + 1) - sum (P j) (P661.callerSides (x j).2.1 ca) (I j) := by
    have hp : 0 < l θ := by rw [← NNReal.coe_pos, hθ0]; positivity
    rcases sides_jump h7 (P661.callerSides (x j).2.1 ca) hp with ⟨i', h', hG⟩ | ⟨hno, -⟩
    · rw [hθ0, div_left_inj' hT.ne', add_left_inj] at h'
      have : I j = i' := by exact_mod_cast h'
      rw [hG, this]
    · exact absurd hθ0 (hno _)
  have hsz := (step_size (x j).2.1 ca hP0 (htr ▸ he) (h6 e (List.mem_of_getElem? he)) hδ hGf).1
  have heq : θ = τ := by
    by_contra hne
    have b1 := iso θ htop hne (hnear.trans (by linarith))
    have b2 := (abs_abs_sub_abs_le _ _).trans hG
    rw [abs_le] at h2 hsz b2
    linarith [h2.1, h2.2, hsz.1, hsz.2, b2.1, b2.2]
  have hfin := leap_near l2 hpos htop
  rw [sides_leap h7 _ hθ0, heq] at hfin
  exact hfin.trans (by linarith)

end

/-- The step of a face is a jump of its length on its side, up to two slots. -/
theorem face_vec {P : ℝ} {b b' : SideLengths} {s : F14.Side} {runs : List ℕ} (h : lengthStep b (.face s runs) = some b') :
    vec P b' - vec P b = on s (((runs.length : ℝ) - 2) / P) := by
  simp only [lengthStep] at h
  split_ifs at h with h1
  cases h
  cases s <;> simp only [SideLengths.get, SideLengths.set] at h1 ⊢
  · have h2 : ((b.left + runs.length - 2 : ℕ) : ℝ) = b.left + runs.length - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    ext i
    fin_cases i
    · simp [vec, on, h2]; ring
    · simp [vec, on]
  · have h2 : ((b.right + runs.length - 2 : ℕ) : ℝ) = b.right + runs.length - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    ext i
    fin_cases i
    · simp [vec, on]
    · simp [vec, on, h2]; ring

end CriticalFK.P1790
#print axioms CriticalFK.P1790.leap_limit
#print axioms CriticalFK.P1790.face_vec
