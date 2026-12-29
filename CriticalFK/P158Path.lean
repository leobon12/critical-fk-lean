import CriticalFK.P158Corner
import CriticalFK.P156Jumps
import CriticalFK.P142Link
import CriticalFK.P165Coalesce

/-! For a regular corner path, the grid functional dominates the product over all
jumps in the limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open F04 P156 S07

/-- The product of `phi (Δ²)` over all jumps. -/
def Pj (v : CornerPath) : ℝ≥0∞ :=
  ⨅ n, ∏ k ∈ Finset.range n, ENNReal.ofReal (phi (jumpSize v k ^ 2))

variable {v : CornerPath} {η η' r : ℝ} {T : ℝ≥0}

lemma leftLim_coord (v : CornerPath) (s : ℝ≥0) :
    Function.leftLim v.2.val s = (sideLeft v .left s, sideLeft v .right s) := by
  rcases eq_or_ne s 0 with rfl | h0
  · have hb : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    rw [leftLim_eq_of_eq_bot _ hb, P142.sideLeft_zero, P142.sideLeft_zero]; rfl
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  have hl := v.2.2.tendsto_nhdsLT_leftLim s
  refine Prod.ext ?_ ?_
  · exact (leftLim_eq_of_tendsto ((continuous_fst.tendsto _).comp hl)).symm
  · exact (leftLim_eq_of_tendsto ((continuous_snd.tendsto _).comp hl)).symm

lemma w1_jump (v : CornerPath) (r : ℝ) (s : ℝ≥0) : w1 r (Function.leftLim v.2.val s) (v.2.val s) =
    ENNReal.ofReal (wt r (sideJump v .left s) * wt r (sideJump v .right s)) := by
  rw [leftLim_coord]; rfl

/-- A visible jump is a jump of the enumeration. -/
lemma big_jump (h : CornerRegular v) {s : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hs : s ∈ bigTimes v.2 T ε) :
    ∃ a, IsJump v (s, a) ∧ ∀ b, b ≠ a → sideJump v b s = 0 := by
  obtain ⟨h0, -, hd⟩ := hs
  have hlt : (s : ℝ≥0∞) < v.1 := by
    by_contra hc
    have hc' : v.1 ≤ s := not_lt.1 hc
    have hv0 := h.2.2.2.2.2.1 s hc'
    have hle : v.1.toNNReal ≤ s := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h.2.1.ne]; exact hc'
    have hl : Function.leftLim v.2.val s = 0 := by
      rcases hle.eq_or_lt with he | hl
      · rw [leftLim_coord, ← he, P142.sideLeft_life h, P142.sideLeft_life h]; rfl
      · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
        refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)] with x hx
        refine (h.2.2.2.2.2.1 x ?_).symm
        rw [← ENNReal.coe_toNNReal h.2.1.ne]; exact ENNReal.coe_le_coe.2 (le_of_lt hx)
    rw [hl, hv0, dist_self] at hd; linarith
  have hne : ¬ (sideJump v .left s = 0 ∧ sideJump v .right s = 0) := by
    rintro ⟨a, b⟩
    have : Function.leftLim v.2.val s = v.2.val s := by
      rw [leftLim_coord]
      exact Prod.ext (sub_eq_zero.1 a).symm (sub_eq_zero.1 b).symm
    rw [this, dist_self] at hd; linarith
  rcases h.2.2.2.2.2.2 s with a | a
  · exact ⟨.right, ⟨h0, hlt, fun b => hne ⟨a, b⟩⟩, fun b hb => by cases b <;> simp_all⟩
  · exact ⟨.left, ⟨h0, hlt, fun b => hne ⟨b, a⟩⟩, fun b hb => by cases b <;> simp_all⟩

lemma Pj_le (h : CornerRegular v) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    Pj v ≤ ∏ s ∈ (bigTimes_finite v.2 T hε).toFinset, w1 r (Function.leftLim v.2.val s) (v.2.val s) := by
  set J := (bigTimes_finite v.2 T hε).toFinset
  have mem : ∀ s ∈ J, s ∈ bigTimes v.2 T ε := fun s => (Set.Finite.mem_toFinset _).1
  have key : ∀ s : J, ∃ n, ∃ a, jumpEnumeration v n = some (s.1, a) ∧ ∀ b, b ≠ a → sideJump v b s.1 = 0 := by
    intro s
    obtain ⟨a, ha, hb⟩ := big_jump h hε (mem s.1 s.2)
    obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 ha
    exact ⟨n, a, hn, hb⟩
  choose n a hn hb using key
  have hinj : Function.Injective n := fun s s' hs => by
    have h1 := hn s; rw [hs, hn s'] at h1
    exact Subtype.ext (congrArg Prod.fst (Option.some.inj h1)).symm
  obtain ⟨M, hM⟩ := (Finset.univ.image n).exists_nat_subset_range
  refine (iInf_le _ M).trans ?_
  refine (Finset.prod_le_prod_of_subset_of_le_one hM fun k _ _ =>
    ENNReal.ofReal_le_one.2 (phi_le_one (sq_nonneg _))).trans ?_
  rw [Finset.prod_image fun x _ y _ hxy => hinj hxy, ← Finset.prod_coe_sort J]
  refine Finset.prod_le_prod fun s _ => ?_
  rw [w1_jump]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj : jumpSize v (n s) = |sideJump v (a s) s.1| := by unfold jumpSize; rw [hn s]
  rw [hj, sq_abs]
  have h1 := hb s
  cases ha : a s
  · rw [h1 .right (by rw [ha]; simp), wt_one (h := 0) (by simpa using hr.le), mul_one]
    exact wt_ge hr.le _ le_rfl
  · rw [h1 .left (by rw [ha]; simp), wt_one (h := 0) (by simpa using hr.le), one_mul]
    exact wt_ge hr.le _ le_rfl

/-- The product of the weights along the grid. -/
lemma Wk_lim (hT : 0 < T) (hr : 0 < r) (v : CornerPath) :
    Tendsto (fun n => Wk r (mesh T n) (n + 1) v.2.val) atTop
      (𝓝 (∏ s ∈ (bigTimes_finite v.2 T (half_pos hr)).toFinset,
        w1 r (Function.leftLim v.2.val s) (v.2.val s))) := by
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => wt r (p.2.1 - p.1.1) * wt r (p.2.2 - p.1.2) with hG
  have hG0 : ∀ p, 0 < G p := fun p => mul_pos (wt_pos _ _) (wt_pos _ _)
  have hGc : Continuous G := ((wt_cont r).comp (by fun_prop)).mul ((wt_cont r).comp (by fun_prop))
  have hF : Continuous fun p => Real.log (G p) := hGc.log fun p => (hG0 p).ne'
  have h := jump_sum hT v.2 hF hr fun x y hxy => by
    have h1 : |y.1 - x.1| ≤ r := by
      rw [abs_sub_comm]; exact ((le_max_left _ _).trans_lt hxy).le
    have h2 : |y.2 - x.2| ≤ r := by
      rw [abs_sub_comm]; exact ((le_max_right _ _).trans_lt hxy).le
    simp only [hG]
    rw [wt_one h1, wt_one h2]; simp
  have e : ∀ (ι : Type) (s : Finset ι) (f : ι → (ℝ × ℝ) × (ℝ × ℝ)),
      ENNReal.ofReal (Real.exp (∑ i ∈ s, Real.log (G (f i)))) = ∏ i ∈ s, w1 r (f i).1 (f i).2 := by
    intro ι s f
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    exact Finset.prod_congr rfl fun i _ => by rw [Real.exp_log (hG0 _)]; rfl
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp h)
  simp only [Function.comp_def, e] at h2
  exact h2

/-- For a fine grid the walk is stopped before the lifetime. -/
lemma HH_ge (hT : 0 < T) (hη' : 0 < η') {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < v.1) (hsT : s < T) (hS : pr (v.2.val s) < η)
    (hlow : ∀ u ≤ s, 2 * η' ≤ (v.2.val u).1 ∧ 2 * η' ≤ (v.2.val u).2) :
    ∀ᶠ n in atTop, Wk r (mesh T n) (n + 1) v.2.val ≤ HH η η' r (mesh T n) (n + 1) v := by
  have hrc := v.2.2.isRightContinuous s
  have e1 : ∀ᶠ x in 𝓝[>] s, pr (v.2.val x) < η ∧ η' < (v.2.val x).1 ∧ η' < (v.2.val x).2 ∧
      (x : ℝ≥0∞) < v.1 ∧ x < T := by
    have c1 : Tendsto (fun x => (v.2.val x).1) (𝓝[>] s) (𝓝 (v.2.val s).1) :=
      (continuous_fst.tendsto _).comp hrc.tendsto
    have c2 : Tendsto (fun x => (v.2.val x).2) (𝓝[>] s) (𝓝 (v.2.val s).2) :=
      (continuous_snd.tendsto _).comp hrc.tendsto
    have hl := hlow s le_rfl
    refine ((c1.add c2).eventually_lt_const hS).and ((c1.eventually_const_lt (by linarith)).and
      ((c2.eventually_const_lt (by linarith)).and (Filter.Eventually.and ?_ ?_)))
    · exact mem_nhdsWithin_of_mem_nhds ((ENNReal.continuous_coe.tendsto s).eventually_lt_const hs)
    · exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsT)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e1
  have hsb : (s : ℝ) < b := hb
  have hm : ∀ᶠ n in atTop, (mesh T n : ℝ) < b - s :=
    (NNReal.tendsto_coe.2 (mesh_zero T)).eventually_lt_const (by simpa using hsb)
  filter_upwards [hm] with n hn
  set δ := mesh T n
  have hδ : 0 < δ := mesh_pos hT n
  have hd : (0 : ℝ) < δ := hδ
  -- a grid point in the good interval
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, s < m * δ ∧ m * δ < b := by
    refine ⟨⌊(s : ℝ) / δ⌋₊ + 1, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe]; push_cast
      have := Nat.lt_floor_add_one ((s : ℝ) / δ)
      rwa [div_lt_iff₀ hd] at this
    · rw [← NNReal.coe_lt_coe]; push_cast
      have := Nat.floor_le (div_nonneg s.2 hd.le)
      rw [le_div_iff₀ hd] at this
      have h2 : ((⌊(s : ℝ) / δ⌋₊ : ℝ)) * δ ≤ s := this
      linarith
  have hg := hb' ⟨hm1, hm2⟩
  have hex : ∃ k : ℕ, pr (v.2.val (k * δ)) < η := ⟨m, hg.1⟩
  set k := Nat.find hex with hk
  have hkm : k ≤ m := Nat.find_min' hex hg.1
  have hle : ∀ i ≤ m, ((i : ℝ≥0) * δ : ℝ≥0) ≤ m * δ := fun i hi => mul_le_mul_left (Nat.cast_le.2 hi) δ
  have hok : okk η η' δ k v.2.val ∧ pr (v.2.val (k * δ)) < η := by
    refine ⟨⟨fun i hi => ?_, fun i hi => not_lt.1 (Nat.find_min hex hi)⟩, Nat.find_spec hex⟩
    rcases le_or_gt ((i : ℝ≥0) * δ) s with h1 | h1
    · have := hlow _ h1; constructor <;> linarith [this.1, this.2]
    · have := hb' ⟨h1, (hle i (hi.trans hkm)).trans_lt hm2⟩
      exact ⟨this.2.1.le, this.2.2.1.le⟩
  have hkv : (((k : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < v.1 :=
    (ENNReal.coe_le_coe.2 (hle k hkm)).trans_lt hg.2.2.2.1
  have hkN : k < n + 1 := by
    have h1 := (hle k hkm).trans_lt hg.2.2.2.2
    rw [← mesh_mul' T n] at h1
    exact Nat.cast_lt.1 (lt_of_mul_lt_mul_right h1 zero_le)
  have hterm : {v : LifetimePath | (((k : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < v.1}.indicator
      (fun v => stp η η' r δ k v.2.val) v = Wk r δ k v.2.val := by
    rw [indicator_of_mem (show v ∈ {v : LifetimePath | (((k : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < v.1} from hkv)]
    exact ite_eq_left hok
  calc Wk r δ (n + 1) v.2.val ≤ Wk r δ k v.2.val :=
        Finset.prod_le_prod_of_subset_of_le_one (Finset.range_mono hkN.le) fun _ _ _ => w1_le _ _
    _ = _ := hterm.symm
    _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => {v : LifetimePath |
        (((k : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < v.1}.indicator (fun v => stp η η' r δ k v.2.val) v)
        (fun _ _ => zero_le) (Finset.mem_range.2 hkN)

theorem Pj_le_liminf (hT : 0 < T) (hη' : 0 < η') (hr : 0 < r) {s : ℝ≥0} (h : CornerRegular v)
    (hs : (s : ℝ≥0∞) < v.1) (hsT : s < T) (hS : pr (v.2.val s) < η)
    (hlow : ∀ u ≤ s, 2 * η' ≤ (v.2.val u).1 ∧ 2 * η' ≤ (v.2.val u).2) :
    Pj v ≤ liminf (fun n => HH η η' r (mesh T n) (n + 1) v) atTop := by
  refine (Pj_le h hr (T := T) (half_pos hr)).trans ?_
  rw [← (Wk_lim hT hr v).liminf_eq]
  exact liminf_le_liminf (HH_ge hT hη' hs hsT hS hlow)

/-- Every regular path satisfies the conditions for fine parameters. -/
lemma params (h : CornerRegular v) (hη : 0 < η) : ∀ᶠ i : ℕ in atTop, ∃ s : ℝ≥0, (s : ℝ≥0∞) < v.1 ∧
    s < (i : ℝ≥0) + 1 ∧ pr (v.2.val s) < η ∧
      ∀ u ≤ s, 2 * (1 / ((i : ℝ) + 1)) ≤ (v.2.val u).1 ∧ 2 * (1 / ((i : ℝ) + 1)) ≤ (v.2.val u).2 := by
  have : (𝓝[<] v.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, P142.life_pos h⟩
  obtain ⟨s, hs1, hs2⟩ := ((h.2.2.1.eventually_lt_const hη).and self_mem_nhdsWithin).exists
  have hs : (s : ℝ≥0∞) < v.1 := (P142.lt_life h).2 hs2
  obtain ⟨d1, hd1, h1⟩ := P165.away_of_regular h .left s hs
  obtain ⟨d2, hd2, h2⟩ := P165.away_of_regular h .right s hs
  have hz : Tendsto (fun i : ℕ => 2 * (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  obtain ⟨M, hM⟩ := exists_nat_gt s
  filter_upwards [hz.eventually_lt_const hd1, hz.eventually_lt_const hd2, eventually_ge_atTop M] with i a b c
  refine ⟨s, hs, hM.trans_le ((Nat.cast_le.2 c).trans (le_add_of_nonneg_right zero_le)), hs1,
    fun u hu => ⟨a.le.trans (h1 u hu), b.le.trans (h2 u hu)⟩⟩

/-- **The corner inequality.** -/
theorem corner_ineq {P : Measure CadlagPath} {Q : Measure CornerPath} {z : ℝ × ℝ}
    (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (hQ : F04.IsCornerTransform P z Q)
    (hreg : ∀ᵐ v ∂Q, CornerRegular v) : ∫⁻ v, Pj v ∂Q ≤ ENNReal.ofReal (phi (pr z ^ 2)) := by
  have step : ∀ η : ℝ, 0 < η → ∫⁻ v, Pj v ∂Q ≤ ENNReal.ofReal (phi (pr z ^ 2) / phi (η ^ 2)) := by
    intro η hη
    have hi : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 1) := fun i => by positivity
    choose r hr hb using fun i : ℕ => stage hP hz hQ (hi i) hη (T := (i : ℝ≥0) + 1)
      (by positivity) (hi i)
    have hle : ∀ᵐ v ∂Q, Pj v ≤ liminf (fun i : ℕ => liminf (fun n =>
        HH η (1 / ((i : ℝ) + 1)) (r i) (mesh ((i : ℝ≥0) + 1) n) (n + 1) v) atTop) atTop := by
      filter_upwards [hreg] with v hv
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [params hv hη] with i ⟨s, a, b, c, d⟩
      exact Pj_le_liminf (by positivity) (hi i) (hr i) hv a b c d
    refine (lintegral_mono_ae hle).trans ((lintegral_liminf_le fun i =>
      Measurable.liminf fun n => meas_HH _).trans ?_)
    have hlim : Tendsto (fun i : ℕ => ENNReal.ofReal (phi (pr z ^ 2) / phi (η ^ 2) + 1 / ((i : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal (phi (pr z ^ 2) / phi (η ^ 2)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (phi (pr z ^ 2) / phi (η ^ 2))
    rw [← hlim.liminf_eq]
    exact liminf_le_liminf (.of_forall hb)
  have hc : Tendsto (fun η : ℝ => ENNReal.ofReal (phi (pr z ^ 2) / phi (η ^ 2))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (phi (pr z ^ 2)))) := by
    have h1 : Tendsto (fun η : ℝ => phi (η ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun η : ℝ => phi (η ^ 2) :=
        phi_cont.comp_continuous (by fun_prop) fun h => mem_Ici.2 (sq_nonneg _)
      have := this.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, phi_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_const_nhds (x := phi (pr z ^ 2))).div h1 one_ne_zero
    rw [div_one] at h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun η hη => step η hη)

end CriticalFK.P158
