import CriticalFK.P1592Law
import CriticalFK.P1645Equal

/-! P1592: the root node of an inherited entry without its area: definition, limit, and the tree built from root and children. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

/-- Lifetime, path, labels and order of a root. -/
abbrev RootData := ℝ≥0∞ × S12.SidePath × (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)

theorem good_root : Good RootData := (good_of ℝ≥0∞).prod (good_path.prod (good_labels.prod good_order))

def rootData (P : ℝ) (n : ℕ) (m : EntryMode) (q : P1193.Word) : RootData :=
  (ENNReal.ofReal (q.2.length / F05.peelingTime P),
    P661.sidesPath P (fun i => (S08.runLengths q.1 (q.2.take i)).getD q.1),
    (fun j => .inr ((slotOf n (m.2.2.1 j) : ℝ) / n)),
    fun j => .inr (if slotOf n (m.2.2.1 j.unpair.1) ≤ slotOf n (m.2.2.1 j.unpair.2) then 0 else 1))

/-- The tree with a given root and given children. -/
def build (z : ℝ≥0∞ × RootData × (ℕ → S12.PrimaryInput)) : S12.PrimaryInput
  | [] => .inr (Encodable.encode ([] : List ℕ), false, false, 0, z.2.1.1, z.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2)
  | i :: a => rebirth (i :: a) (z.2.2 i a)

theorem rebirth_continuous (a : List ℕ) : Continuous (rebirth a) :=
  continuous_id.sumMap (continuous_const.prodMk continuous_snd)

theorem build_continuous : Continuous build := continuous_pi fun a => by
  cases a with
  | nil =>
    unfold build
    exact continuous_inr.comp (by fun_prop)
  | cons i a =>
    exact (rebirth_continuous _).comp ((continuous_apply a).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))

theorem build_root (P : ℝ) (n : ℕ) (m : EntryMode) (q : P1193.Word) (V : ℕ) (t : ℕ → S12.PrimaryInput) :
    build (ENNReal.ofReal (pairAreaUnit P * V), rootData P n m q, t) [] = .inr (rootNode P n m q V) := rfl

def rootLim (r : ℝ) (m : EntryMode) (v : S07.CornerPath) : RootData :=
  (ENNReal.ofReal (r * v.1.toReal), P661.limPath v r, (fun j => .inr (val (m.2.2.1 j))),
    fun j => .inr (if val (m.2.2.1 j.unpair.1) ≤ val (m.2.2.1 j.unpair.2) then 0 else 1))

theorem rootLim_measurable (r : ℝ) (m : EntryMode) : Measurable (rootLim r m) := by
  have h1 : Measurable fun v : S07.CornerPath => P661.limPath v r := P1645.limPath_measurable.comp (measurable_id.prodMk measurable_const)
  have h2 : Measurable fun v : S07.CornerPath => ENNReal.ofReal (r * v.1.toReal) :=
    (measurable_fst.ennreal_toReal.const_mul r).ennreal_ofReal
  exact h2.prodMk (h1.prodMk measurable_const)

theorem slot_ratio {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {s : ℕ → Unit ⊕ ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : Tendsto s atTop (𝓝 (.inr x))) : Tendsto (fun j => (slotOf (n j) (s j) : ℝ) / n j) atTop (𝓝 x) := by
  have hnr : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 : ∀ᶠ j in atTop, s j = .inr (val (s j)) := by
    filter_upwards [hs.eventually (isOpen_range_inr.mem_nhds (mem_range_self x))] with j ⟨y, hy⟩
    rw [← hy]; rfl
  have h2 : Tendsto (fun j => val (s j)) atTop (𝓝 x) := (val_continuous.tendsto _).comp hs
  have h3 : Tendsto (fun j => max (val (s j)) 0) atTop (𝓝 x) := by
    have := h2.max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_eq_left hx.1] at this
  have h4 : Tendsto (fun j => (⌊val (s j) * n j⌋₊ : ℝ) / n j) atTop (𝓝 x) := by
    have h5 : Tendsto (fun j => max (val (s j)) 0 - 1 / (n j : ℝ)) atTop (𝓝 x) := by
      have := h3.sub (tendsto_const_nhds.div_atTop hnr (a := (1 : ℝ)))
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h5 h3 ?_ ?_
    · filter_upwards [hn.eventually_gt_atTop 0] with j hj
      have hj : (0 : ℝ) < n j := by exact_mod_cast hj
      rw [le_div_iff₀ hj, sub_mul, one_div_mul_cancel hj.ne', max_mul_of_nonneg _ _ hj.le, zero_mul]
      have a1 := (Nat.lt_floor_add_one (val (s j) * n j)).le
      have a2 : (0 : ℝ) ≤ ⌊val (s j) * n j⌋₊ := by positivity
      rw [sub_le_iff_le_add]
      exact max_le a1 (by linarith)
    · filter_upwards [hn.eventually_gt_atTop 0] with j hj
      have hj : (0 : ℝ) < n j := by exact_mod_cast hj
      rw [div_le_iff₀ hj, max_mul_of_nonneg _ _ hj.le, zero_mul]
      rcases le_total 0 (val (s j) * n j) with a | a
      · exact (Nat.floor_le a).trans (le_max_left _ _)
      · rw [Nat.floor_of_nonpos a]; simp
  have h6 := h4.min (tendsto_const_nhds (x := (1 : ℝ)))
  rw [min_eq_left hx.2] at h6
  refine h6.congr' ?_
  filter_upwards [h1, hn.eventually_gt_atTop 0] with j a b
  have hj : (0 : ℝ) < n j := by exact_mod_cast b
  have e : slotOf (n j) (s j) = min ⌊val (s j) * n j⌋₊ (n j) := by
    conv_lhs => rw [a]
    rfl
  rw [e, Nat.cast_min, ← min_div_div_right hj.le, div_self hj.ne']

theorem slot_outside {n : ℕ} {s : Unit ⊕ ℝ} (h : insideLabel s = false) : slotOf n s = n := by
  cases s with
  | inl u => rfl
  | inr y =>
    have hy : 1 ≤ y := by simpa [insideLabel] using h
    refine min_eq_right (Nat.le_floor ?_)
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith

variable {P : ℕ → ℝ} {n : ℕ → ℕ} {m' : ℕ → EntryMode} {r : ℝ} {m : EntryMode} {e : EntryExtra}

theorem root_tendsto (hm : Reg m e) (hb : m.1 = false) (hr : 0 < r) (h : Near P n m' r m e) {q : ℕ → P1193.Word} {v : S07.CornerPath}
    (hv : S07.CornerRegular v) (hq : ∀ᶠ j in atTop, ∀ i, ∃ c, S08.runLengths (q j).1 ((q j).2.take i) = some c)
    (H : ∀ ε > 0, ∀ᶠ j in atTop, S48.PathNearLate ε (n j) (q j).1 (q j).2 v) :
    Tendsto (fun j => rootData (P j) (n j) (m' j) (q j)) atTop (𝓝 (rootLim r m v)) := by
  have hnr : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
    refine (h.size.pos_mul_atTop hr h.scale).congr' ?_
    filter_upwards [h.scale.eventually_gt_atTop 0] with j hj; field_simp
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 hnr
  have hn2 : ∀ᶠ j in atTop, 2 ≤ n j := hn.eventually_ge_atTop 2
  obtain h1 | ⟨-, h1 | ⟨h0, -, h1, hk, hd, -⟩⟩ := hm
  · cases h1
  · rw [hb] at h1; cases h1
  have hl : ∀ k, Tendsto (fun j => (m' j).2.2.1 k) atTop (𝓝 (m.2.2.1 k)) := fun k =>
    ((show Continuous fun x : EntryMode => x.2.2.1 k by fun_prop).tendsto m).comp h.mode
  have hin : ∀ k, val (m.2.2.1 k) ∈ Icc (0 : ℝ) 1 ∧ m.2.2.1 k = .inr (val (m.2.2.1 k)) := fun k => by
    rcases hk k with ⟨-, a⟩ | ⟨-, x, hx, a⟩ <;> rw [a]
    · exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
    · exact ⟨⟨h0.trans hx.1.le, hx.2.le.trans h1⟩, rfl⟩
  have hs : ∀ k, Tendsto (fun j => (slotOf (n j) ((m' j).2.2.1 k) : ℝ) / n j) atTop (𝓝 (val (m.2.2.1 k))) := fun k =>
    slot_ratio hn (hin k).1 (by have := hl k; rwa [(hin k).2] at this)
  have hout : ∀ k, e.1 k = false → ∀ᶠ j in atTop, slotOf (n j) ((m' j).2.2.1 k) = n j := fun k hk0 => by
    have a : Tendsto (fun j => (entryExtra (m' j)).1 k) atTop (𝓝 (e.1 k)) :=
      ((show Continuous fun x : EntryExtra => x.1 k by fun_prop).tendsto e).comp (h.extra hb)
    rw [hk0] at a
    filter_upwards [a.eventually ((isOpen_discrete {false}).mem_nhds rfl)] with j hj using slot_outside hj
  have hlt : ∀ k l, val (m.2.2.1 k) < val (m.2.2.1 l) →
      ∀ᶠ j in atTop, slotOf (n j) ((m' j).2.2.1 k) < slotOf (n j) ((m' j).2.2.1 l) := fun k l hkl => by
    filter_upwards [(hs k).eventually_lt (hs l) hkl, hn.eventually_gt_atTop 0] with j a b
    have hj : (0 : ℝ) < n j := by exact_mod_cast b
    exact_mod_cast (div_lt_div_iff_of_pos_right hj).1 a
  have hord : ∀ k l, ∀ᶠ j in atTop, (slotOf (n j) ((m' j).2.2.1 k) ≤ slotOf (n j) ((m' j).2.2.1 l) ↔ val (m.2.2.1 k) ≤ val (m.2.2.1 l)) :=
    fun k l => by
    rcases lt_trichotomy (val (m.2.2.1 k)) (val (m.2.2.1 l)) with a | a | a
    · filter_upwards [hlt k l a] with j b using iff_of_true b.le a.le
    · rcases hk k with ⟨b, c⟩ | ⟨b, x, hx, c⟩
      · rcases hk l with ⟨b', c'⟩ | ⟨b', x', hx', c'⟩
        · filter_upwards [hout k b, hout l b'] with j d d' using iff_of_true (by rw [d, d']) a.le
        · rw [c, c'] at a
          change (1 : ℝ) = x' at a
          linarith [hx'.2]
      · have : k = l := hd k l b (by rw [(hin k).2, (hin l).2, a])
        subst this
        exact .of_forall fun j => iff_of_true le_rfl le_rfl
    · filter_upwards [hlt l k a] with j b using iff_of_false (not_le.2 b) (not_le.2 a)
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
  · exact (ENNReal.continuous_ofReal.tendsto _).comp (P661.lifetime_tendsto h.scale hn2 h.size H)
  · refine P661.sidesPath_tendsto h.scale hn2 hr.le h.size hv ?_ H
    filter_upwards [hq] with j hj i
    obtain ⟨c, hc⟩ := hj i
    rw [hc]; rfl
  · exact tendsto_pi_nhds.2 fun k => (continuous_inr.tendsto _).comp (hs k)
  · refine tendsto_pi_nhds.2 fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [hord k.unpair.1 k.unpair.2] with j hj
    simp only [hj]

end CriticalFK.P1592
