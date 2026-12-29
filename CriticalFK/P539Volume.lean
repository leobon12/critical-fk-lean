import CriticalFK.P539Read

/-! P539: perimeter and volume in units of P, side areas, and the complete reading. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

/-- The unit of length at the volume of the map is P e^h. -/
theorem size_unit {P : ℕ → ℝ} {m : ℕ → ℕ} {h : ℝ} (hP : Tendsto P atTop atTop) (hm : ∀ n, 0 < m n)
    (hx : Tendsto (fun n => pairAreaUnit (P n) * (2 * (m n : ℝ))) atTop (𝓝 (Real.exp (2 * h)))) :
    Tendsto (fun n => S03.B (m n) / P n) atTop (𝓝 (Real.exp h)) := by
  set x := fun n => pairAreaUnit (P n) * (2 * (m n : ℝ)) with hxd
  have hL : Tendsto (fun n => Real.log (P n)) atTop atTop := Real.tendsto_log_atTop.comp hP
  have hlog : Tendsto (fun n => Real.log (x n)) atTop (𝓝 (2 * h)) := by
    have := ((Real.continuousAt_log (Real.exp_pos (2 * h)).ne').tendsto).comp hx
    rwa [Real.log_exp] at this
  have hLL : Tendsto (fun n => Real.log (Real.log (P n)) / Real.log (P n)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hL
  have h5 (n : ℕ) : x n = 16 / Real.pi ^ 2 * (m n * (Real.log (P n) ^ 2 / P n ^ 2)) := by
    simp only [hxd, pairAreaUnit]; field_simp; ring
  have hr : Tendsto (fun n => Real.log (m n) / Real.log (P n)) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n => (Real.log (x n) - Real.log (16 / Real.pi ^ 2)) / Real.log (P n) -
        2 * (Real.log (Real.log (P n)) / Real.log (P n)) + 2) atTop (𝓝 (0 - 2 * 0 + 2)) :=
      (((hlog.sub_const _).div_atTop hL).sub (hLL.const_mul 2)).add_const 2
    rw [show (0 : ℝ) - 2 * 0 + 2 = 2 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with n h2 h3
    have h4 : (0 : ℝ) < m n := by exact_mod_cast hm n
    have h7 : Real.log (Real.log (P n) ^ 2 / P n ^ 2) = 2 * Real.log (Real.log (P n)) - 2 * Real.log (P n) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
    rw [h5, Real.log_mul (by positivity) (by positivity), Real.log_mul h4.ne' (by positivity), h7]
    field_simp
    ring
  have hsq : Tendsto (fun n => (S03.B (m n) / P n) ^ 2) atTop (𝓝 (Real.exp h ^ 2)) := by
    have h1 := (hx.div_const 4).mul (hr.pow 2)
    rw [show Real.exp (2 * h) / 4 * 2 ^ 2 = Real.exp h ^ 2 by rw [two_mul, Real.exp_add]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with n h2 h3
    have h4 : (0 : ℝ) ≤ m n := by positivity
    have h6 : √(m n : ℝ) ^ 2 = m n := Real.sq_sqrt h4
    rw [h5, S03.B]
    field_simp
    rw [h6]
    ring
  have h1 := (Real.continuous_sqrt.tendsto _).comp hsq
  rw [Real.sqrt_sq (Real.exp_pos h).le] at h1
  refine h1.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with n h2
  exact Real.sqrt_sq (div_nonneg (by unfold S03.B; positivity) h2.le)

/-- Everything which is read: area, loops, central loop, areas of the two sides, half the logarithm of the volume,
and the perimeter in units of P. -/
abbrev Reading := ((ST2.SphereProbability × LoopCollection) × Loop) × (ℝ × ℝ) × ℝ × ℝ

def read (P : ℝ) (z : PalmSample) : Reading :=
  (((areaRead z,loopsRead z),centralRead z),(markedFillingArea (markOf z) false,markedFillingArea (markOf z) true),
    (1 / 2 * Real.log (pairAreaUnit P * (2 * ((ST4.size z.1 : ℕ) : ℝ))),(palmBlue z : ℝ) / P))

/-- The reading of the limit; L is a Borel version of the length. -/
def limitRead (L : ST2.State × Loop → ℝ) (q : SphereMarked × ℝ) : Reading :=
  ((((P513.normalized q.1.1).1.2,(P513.normalized q.1.1).2),q.1.2.1.map (S16.prescribedNormalization q.1.1.2)),
    (P192.sideRead false q.1,P192.sideRead true q.1),(q.2,L (q.1.1.1.1,q.1.2.1) * Real.exp q.2))

theorem read_measurable (P : ℝ) : Measurable (read P) := by
  have h1 {X : Type} [MeasurableSpace X] (f : PalmSample → X)
      (h : ∀ (k : ℕ) (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k)) (s s' : Seeds) (p p'),
        f ⟨k,((⟨c,p⟩,s),d)⟩ = f ⟨k,((⟨c,p'⟩,s'),d)⟩) : Measurable f :=
    measurable_marks (fun k c d s => by
      rcases isEmpty_or_nonempty (ST1.MarkTriple (ST1.representative c).1.val) with h0 | ⟨⟨p₀⟩⟩
      · exact measurable_of_empty _
      · rw [show (fun p : ST1.MarkTriple (ST1.representative c).1.val => f ⟨k,((⟨c,p⟩,s),d)⟩) =
          fun _ => f ⟨k,((⟨c,p₀⟩,s),d)⟩ from funext fun p => h k c d s s p p₀]
        exact measurable_const) fun k x d s s' => h k x.1 d s s' x.2 x.2
  exact ((areaRead_measurable.prodMk loopsRead_measurable).prodMk centralRead_measurable).prodMk
    (((h1 _ fun _ _ _ _ _ _ _ => rfl).prodMk (h1 _ fun _ _ _ _ _ _ _ => rfl)).prodMk
      ((h1 (fun z => 1 / 2 * Real.log (pairAreaUnit P * (2 * ((ST4.size z.1 : ℕ) : ℝ)))) fun _ _ _ _ _ _ _ => rfl).prodMk
        (h1 (fun z => (palmBlue z : ℝ) / P) fun _ _ _ _ _ _ _ => rfl)))

theorem limitRead_measurable {L : ST2.State × Loop → ℝ} (hL : Measurable L) : Measurable (limitRead L) := by
  have h1 : Measurable fun q : SphereMarked × ℝ => P513.normalized q.1.1 :=
    P513.measurable_normalized.comp measurable_fst.fst
  have h2 : Measurable fun q : SphereMarked × ℝ => q.1.2.1.map (S16.prescribedNormalization q.1.1.2) :=
    (P704.gaugeLoop_measurable .marks).comp measurable_fst
  have h3 (b) : Measurable fun q : SphereMarked × ℝ => P192.sideRead b q.1 := (P192.measurable_sideRead b).comp measurable_fst
  have h4 : Measurable fun q : SphereMarked × ℝ => L (q.1.1.1.1,q.1.2.1) :=
    hL.comp (measurable_fst.fst.fst.fst.prodMk measurable_fst.snd.fst)
  have h5 : Measurable fun s : ST2.State => s.2 := continuous_snd.measurable
  exact (((h5.comp h1.fst).prodMk h1.snd).prodMk h2).prodMk (((h3 false).prodMk (h3 true)).prodMk
    (measurable_snd.prodMk (h4.mul (Real.measurable_exp.comp measurable_snd))))

theorem read_limit {z : ℕ → PalmSample} {P : ℕ → ℝ} {S : SphereMarked} {h : ℝ} {L : ST2.State × Loop → ℝ}
    (hS : S.2.2 = false) (hL : intrinsicLength S.1.1.1 S.2.1 = L (S.1.1.1,S.2.1)) (hP : Tendsto P atTop atTop)
    (h1 : Normalizes z S) (h2 : CentralNear z S) (h3 : MarkedComparison (fun j => markOf (z j)) S)
    (h4 : Tendsto (fun j => pairAreaUnit (P j) * (2 * ((z j).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * h)))) :
    Tendsto (fun n => read (P n) (z n)) atTop (𝓝 (limitRead L (S,h))) := by
  obtain ⟨H, η, -, -, -, -, -, -, -, -, h5, h6⟩ := h3
  have e (n) : ((ST4.size (z n).1 : ℕ) : ℝ) = (z n).1 + 1 := by simp [ST4.size]
  have h4' : Tendsto (fun j => pairAreaUnit (P j) * (2 * ((ST4.size (z j).1 : ℕ) : ℝ))) atTop
    (𝓝 (Real.exp (2 * h))) := by simpa only [e] using h4
  refine Tendsto.prodMk_nhds (((area_limit h1).prodMk_nhds (loops_limit h1)).prodMk_nhds (central_limit h2))
    (Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_) (Tendsto.prodMk_nhds ?_ ?_))
  · have h7 := h5 false
    simp only [hS] at h7
    exact h7
  · have h7 := h5 true
    simp only [hS] at h7
    exact h7
  · have h7 := (((Real.continuousAt_log (Real.exp_pos (2 * h)).ne').tendsto).comp h4').const_mul (1 / 2)
    rw [Real.log_exp, show (1 / 2 : ℝ) * (2 * h) = h by ring] at h7
    exact h7
  · have h7 := h6.mul (size_unit hP (fun n => (ST4.size (z n).1).pos) h4')
    rw [hL] at h7
    refine h7.congr' ?_
    filter_upwards [(size_unit hP (fun n => (ST4.size (z n).1).pos) h4').eventually_ne (Real.exp_pos h).ne'] with n hn
    have h8 : S03.B (ST4.size (z n).1) ≠ 0 := fun h9 => hn (by rw [h9, zero_div])
    exact div_mul_div_cancel₀ h8

end CriticalFK.P539
