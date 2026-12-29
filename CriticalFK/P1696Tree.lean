import CriticalFK.P1696Flags
import CriticalFK.P874Reserve

/-! P1696: branches of trees of callers, their perimeters, and what the cut and the named callers give. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1696
open S08 I01 P1153 P1159 P1163 P560

theorem child_tree {x : PalmSample} {d b : FanCaller (ST1.representative x.2.1.1.1)} {r : ℕ} (h : (callerChildren x.2.1 d)[r]? = some b)
    (P u : ℝ) : subtree [r] (callerTree x.2.1 d P u) = callerTree x.2.1 b P u := by
  funext l
  have h1 : descendCaller x.2.1 d ([r] ++ l) = descendCaller x.2.1 b l := by
    simp only [List.singleton_append, descendCaller, h, Option.bind_some]
  simp only [subtree, below, List.cons_ne_nil, ite_false, callerTree, h1]
  cases descendCaller x.2.1 b l <;> rfl

theorem subtree_empty (r : ℕ) : subtree [r] S12.emptyPrimary = S12.emptyPrimary := by funext l; rfl

theorem perimOf_rekey (n : ℕ) (v : Unit ⊕ S12.PrimaryNode) : P594.perimOf (rekey n v) = P594.perimOf v := by cases v <;> rfl

theorem perimOf_root (l : S12.Address) (t : S12.PrimaryInput) : P594.perimOf (subtree l t []) = P594.perimOf (t l) := by
  have h0 : below l [] = l := by unfold below; split_ifs with h <;> simp [h]
  rw [subtree, h0, perimOf_rekey]

/-- A limit of trees of callers with positive perimeter: the callers are there and large. -/
theorem root_big {P : ℕ → ℝ} {x : ℕ → PalmSample} (hP : ∀ n, 1 < P n)
    {o : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} {X : S12.PrimaryInput}
    (h : Tendsto (fun j => ((o j).map fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary) V (𝓝 X))
    (hs : 0 < P594.perimOf (X [])) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in (V : Filter ℕ), ∃ d, o j = some d ∧ η * P j ≤ d.disk.filling.1 := by
  have h0 := (tendsto_pi_nhds.1 h) []
  cases hX : X [] with
  | inl _ => rw [hX] at hs; exact absurd hs (lt_irrefl _)
  | inr w =>
    rw [hX] at h0 hs
    let φ : Unit ⊕ S12.PrimaryNode → S12.SidePath := Sum.elim (fun _ => stepWordPath 0 []) path
    have hφ : Continuous φ := continuous_const.sumElim (by unfold path; fun_prop)
    have h1 : Tendsto (fun j => φ (((o j).map fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary [])) V
        (𝓝 (path w)) := (hφ.tendsto _).comp h0
    have hat : ContinuousAt (fun t => path w t) 0 := by
      have hr : ContinuousWithinAt (fun t => path w t) (Ioi 0) 0 := (path w).cadlag.1 0
      have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
      rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
    have hev : Tendsto (fun w : S12.SidePath => w 0) (𝓝 (path w)) (𝓝 (path w 0)) :=
      tendsto_of_seq_tendsto fun u hu => P661.tendsto_eval hu hat
    have h2 := hev.comp h1
    have hc : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
    have h3 := (hc.tendsto _).comp h2
    have hs : 0 < path w 0 0 + path w 0 1 := hs
    refine ⟨(path w 0 0 + path w 0 1) / 2, by positivity, ?_⟩
    have hopen : ∀ᶠ v in 𝓝 (Sum.inr w : Unit ⊕ S12.PrimaryNode), v ∈ range (Sum.inr : S12.PrimaryNode → _) :=
      isOpen_range_inr.mem_nhds ⟨w, rfl⟩
    filter_upwards [h0.eventually hopen, h3.eventually_const_lt (half_lt_self hs)] with j ⟨w', hw'⟩ hj
    cases ho : o j with
    | none => rw [ho] at hw'; cases hw'
    | some d =>
      refine ⟨d, rfl, ?_⟩
      have hj : _ < tot (φ (((o j).map fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary [])) 0 := hj
      rw [ho] at hj
      have hj : (path w 0 0 + path w 0 1) / 2 < tot (callerPath (x j).2.1 d (P j)) 0 := hj
      rw [P661.callerPath_eq, tot_sides (hP j), zero_div, Nat.floor_zero] at hj
      unfold sum at hj
      have hP0 : 0 < P j := one_pos.trans (hP j)
      rw [lt_div_iff₀ hP0] at hj
      have hb := (P874.frame_lengths d.disk.boundary d.sourceIndex
        (d.disk.boundary.idxOf ((d.target (x j).2.1).getD d.active))).1
      rw [P656.boundary_length] at hb
      have e2 : P661.callerSides (x j).2.1 d 0 = S48.callerSplit (x j).2.1 d := by simp [P661.callerSides]
      rw [e2] at hj
      refine hj.le.trans ?_
      exact_mod_cast hb

/-- The trees which are given: entries of sweeps, trees of the named callers below e, children of entries of terminals. -/
def Given (c : FiniteChartCode) (C : ChartCut c) (e : S12.Address) (T : S12.Address → S12.PrimaryInput) (X : S12.PrimaryInput) : Prop :=
  (∃ b ι, ¬ TermIndex c b ι ∧ X = C.2.2 b ι) ∨ (∃ g ∈ names c, P594.Above e g ∧ X = T g) ∨
    ∃ b ι r, TermIndex c b ι ∧ X = subtree [r] (C.2.2 b ι)

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

theorem entry_lim (h : Run c P x m t C) (b) (ι : ℕ) : Tendsto (fun j => ((cutEntry c (x j) (P j) (m j) b ι).map
    fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary) V (𝓝 (C.2.2 b ι)) :=
  ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 h.cut.snd_nhds.snd_nhds) b)) ι).mono_left V_le

end
end CriticalFK.P1696
