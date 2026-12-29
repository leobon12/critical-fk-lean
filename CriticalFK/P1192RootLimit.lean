import CriticalFK.P1192Root
import CriticalFK.P872Ring
import CriticalFK.P874
import CriticalFK.P874Reserve

/-! P1192, gap 2, limit part: at almost every sample the perimeters of both roots over the scale have one
positive limit, and every label of their pools has a limit inside of the rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1192
open I01 P564 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- The central cut exists and is balanced. -/
def GoodCut (x : PalmSample) : Prop :=
  (∃ pair, embeddedCut (markedLoop x) = some pair) ∧ 0 < palmBlue x ∧ S03.centralWindow (palmBlue x) (palmRed x)

theorem goodCut_ae (hp : IsPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ j, GoodCut (p.finite j ω) :=
  P872.finite_ae hp fun P => by
    filter_upwards [P872.palm_ae P, P874.window_ae P] with x h1 h2
    exact ⟨h1.1,h2⟩

/-- Two numbers in the central window have the same limit. -/
theorem window_limit {k l : ℕ → ℕ} {P : ℕ → ℝ} {r : ℝ} (hP : Tendsto P atTop atTop)
    (hk : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 r)) (hw : ∀ᶠ j in atTop, S03.centralWindow (k j) (l j)) :
    Tendsto (fun j => (l j : ℝ) / P j) atTop (𝓝 r) := by
  have h1 : Tendsto (fun j => ((k j : ℝ) / P j) ^ (3/4 : ℝ) * (P j) ^ (-(1/4) : ℝ)) atTop (𝓝 (r ^ (3/4 : ℝ) * 0)) :=
    (hk.rpow_const (.inr (by norm_num))).mul ((tendsto_rpow_neg_atTop (by norm_num)).comp hP)
  rw [mul_zero] at h1
  have h2 : Tendsto (fun j => (l j : ℝ) / P j - (k j : ℝ) / P j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hw, hP.eventually_gt_atTop 0] with j hj hPj
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hPj]
    refine (div_le_div_of_nonneg_right hj hPj.le).trans (le_of_eq ?_)
    rw [Real.div_rpow (Nat.cast_nonneg _) hPj.le, div_mul_eq_mul_div, div_eq_div_iff hPj.ne' (by positivity),
      mul_assoc, ← Real.rpow_add_one hPj.ne']
    norm_num
  simpa using h2.add hk

/-- **Limits at the two roots.** -/
theorem root_limits (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, 0 < (p.limit ω).perimeter [] ∧
    ∀ a, IsRoot a → Tendsto (fun j => (rootSize (p.finite j ω) a : ℝ) / p.scale j) atTop
        (𝓝 ((p.limit ω).perimeter [])) ∧
      ∀ k, ∃ σ ∈ Ioo (0:ℝ) 1, Tendsto (fun j => (birthMarkValue (p.finite j ω) (a,k+1) : ℝ) / p.scale j) atTop
        (𝓝 (σ * (p.limit ω).perimeter [])) := by
  filter_upwards [goodCut_ae hp.1, seed_range hp.1, P872.labels_of_marked hp, hp.1.2.2.1.2.2.1,
    hp.1.2.2.2.1.1] with ω h1 hseed h3 h4 h5
  obtain ⟨⟨v,hv⟩,hpos,-⟩ := h4
  have hP := hp.1.1
  have hblue : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop
      (𝓝 ((p.limit ω).perimeter [])) := P872.blue_limit hP (fun j => (h1 j).1) hv (h3 []).2.2.2
  have hred : Tendsto (fun j => (palmRed (p.finite j ω) : ℝ) / p.scale j) atTop
      (𝓝 ((p.limit ω).perimeter [])) :=
    window_limit hP hblue (.of_forall fun j => (h1 j).2.2)
  have hsize : ∀ a, IsRoot a → Tendsto (fun j => (rootSize (p.finite j ω) a : ℝ) / p.scale j) atTop
      (𝓝 ((p.limit ω).perimeter [])) := by
    rintro a (rfl | rfl)
    · simpa [rootSize] using hblue
    · simpa [rootSize] using hred
  have hact : ∀ a, IsRoot a → a ∈ S12.activeCallers (primaryExperiment p) ω := by
    intro a ha
    have hnode := (h3 a).2.2.2
    have hex : ∃ w, (p.limit ω).tree a = .inr w := by
      rcases ht : (p.limit ω).tree a with ⟨⟩ | w
      · obtain ⟨j, hj⟩ := ((P872.present_ae hnode).1 ht).exists
        obtain ⟨pair, hc⟩ := (h1 j).1
        obtain ⟨D,-,hD,-⟩ := root_caller ha hc
        rw [hD] at hj; cases hj
      · exact ⟨w,rfl⟩
    obtain ⟨w,hw⟩ := hex
    refine ⟨⟨w,hw⟩,.inr (.inl ?_),?_⟩
    · have h6 := (P874.node_limit hw hnode).1
      have h7 : Tendsto (fun j => (Sum.elim (fun _ => w) id (finitePrimary (p.finite j ω) (p.scale j)
          (pairAreaUnit (p.scale j)) a) : S12.PrimaryNode).2.1) atTop (𝓝 w.2.1) :=
        ((continuous_fst.comp continuous_snd).tendsto w).comp h6
      have h8 : w.2.1 = true := by
        refine tendsto_nhds_unique h7 (tendsto_const_nhds.congr fun j => ?_)
        obtain ⟨pair, hc⟩ := (h1 j).1
        obtain ⟨D,-,hD,-⟩ := root_caller ha hc
        simp [finitePrimary, hD, callerNode, freshCaller]
      change (p.limit ω).positive a = true
      simp [PrimaryLimit.positive, PrimaryLimit.node, hw, h8]
    · have h6 : Tendsto (fun j => (rootSize (p.finite j ω) a : ℝ) / p.scale j) atTop
          (𝓝 ((p.limit ω).perimeter a)) := by
        refine P874.length_limit hP hw hnode (.of_forall fun j d hd => ?_)
        obtain ⟨pair, hc⟩ := (h1 j).1
        obtain ⟨D,-,hD,hs,-⟩ := root_caller ha hc
        cases hD.symm.trans hd
        rw [← hs]; rfl
      change 0 < (p.limit ω).perimeter a
      rw [tendsto_nhds_unique h6 (hsize a ha)]
      exact hpos
  refine ⟨hpos,fun a ha => ⟨hsize a ha,fun k => ?_⟩⟩
  have hσ : (p.limit ω).targets a k ∈ Ioo (0:ℝ) 1 := (h5.1.1 a (hact a ha) k).2
  have hpos : 0 < (p.limit ω).perimeter [] := hpos
  refine ⟨_,hσ,?_⟩
  have h6 := spot_limit hP (hsize a ha) ((h3 a).2.1 k) (.of_forall fun j => hseed j _)
  rw [max_eq_left (mul_nonneg hσ.1.le hpos.le)] at h6
  refine h6.congr fun j => ?_
  obtain ⟨pair, hc⟩ := (h1 j).1
  obtain ⟨D,h7,hD,hs,hn⟩ := root_caller ha hc
  rw [fresh_value h7 hn, hs]
  simp [finitePrimaryTarget, hD, freshCaller]

end CriticalFK.P1192
