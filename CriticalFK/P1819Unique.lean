import CriticalFK.P1819Paths
import CriticalFK.P1651Balance

/-! P1819: the limit of the axes depends on the limit tree and the marks only: two sequences of finite maps with the same tree and
marks, put alternately into one sequence, are again a sequence with this tree. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1159 P1651

/-- The conditions which one finite map must satisfy from some size on: rings and slices balanced up to 1/(n+1). -/
def Even (i : S12.Address × ℕ) (P : ℝ) (x : PalmSample) : Prop :=
  ringBalanced (unitFrac i.2) P (key i.1 [] x) ∧ slicesBalanced (unitFrac i.2) P (key i.1 [] x) ∧
    centralBalanced (unitFrac i.2) P (key [] [] x)

/-- A sequence of finite maps x j at the scales P j with the limit tree t, together with marks m, for the chart c. -/
structure Track (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (m : MosaicMarks) : Prop where
  scale : Tendsto P atTop atTop
  tree : TreeGood t
  apart : Apart t
  quiet : Quiet t m.1
  node : ∀ a, Tendsto (fun j => finitePrimary (x j) (P j) (pairAreaUnit (P j)) a) atTop (𝓝 (t a))
  even : ∀ i, ∀ᶠ j in atTop, Even i (P j) (x j)
  place : ∀ j, Nonempty (Placement (x j))
  seeds : ∀ j (q : SeedKey), (x j).2.1.2 q ∈ Ico (0:ℝ) 1
  real : ∀ᶠ j in atTop, c.Realized (x j) (P j) m

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks}

theorem Track.ring (g : Track c P x t m) (a : S12.Address) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, Balanced (x j) (P j) a ε := by
  obtain ⟨n, hn⟩ := exists_unitFrac hε
  filter_upwards [g.even (a, n), g.scale.eventually_ge_atTop 1] with j hj hP e he side runs hs
  exact (hj.1 e he side runs hs).trans_le (frac_mul_le hn hP)

theorem Track.fit (g : Track c P x t m) (H : ∀ j, Placement (x j)) : Fit (seqData P x t H) () m := by
  obtain ⟨h1, h2⟩ := SeqBase_of P x t H g.tree ⟨g.scale, g.node, g.ring⟩
  refine ⟨h1, (sliceBalance_iff _ _).2 ⟨fun ε hε => ?_, fun ε hε a => ?_⟩, g.quiet, h2, g.seeds, g.apart⟩
  · obtain ⟨n, hn⟩ := exists_unitFrac hε
    filter_upwards [g.even ([], n), g.scale.eventually_ge_atTop 1] with j hj hP lo hi h5 h6
    have h7 : panelBalanced _ _ _ := (centralBalanced_key (unitFrac n) (P j) (x j)).mp hj.2.2
    exact (h7 lo hi h5 h6).trans_le (frac_mul_le hn hP)
  · obtain ⟨n, hn⟩ := exists_unitFrac hε
    filter_upwards [g.even (a, n), g.scale.eventually_ge_atTop 1] with j hj hP e he side runs hs lo hi h5 h6
    exact (hj.2.1 e he side runs hs lo hi h5 h6).trans_le (frac_mul_le hn hP)

/-- **The axes converge.** -/
theorem Track.limit (g : Track c P x t m) : ∃ w, Tendsto (fun j => finiteScales c (x j) (P j) m) atTop (𝓝 w) :=
  axes_limit (g.fit fun j => (g.place j).some) g.real

/-! ## Two sequences alternately -/

def mix {E : Type*} (u w : ℕ → E) (n : ℕ) : E := if n % 2 = 0 then u (n / 2) else w (n / 2)

theorem half_atTop : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero

theorem mix_ev {E F : Type*} {S : E → F → Prop} {u w : ℕ → E} {u' w' : ℕ → F} (h : ∀ᶠ j in atTop, S (u j) (u' j))
    (h' : ∀ᶠ j in atTop, S (w j) (w' j)) : ∀ᶠ n in atTop, S (mix u w n) (mix u' w' n) := by
  filter_upwards [half_atTop.eventually h, half_atTop.eventually h'] with n h1 h2
  unfold mix
  split_ifs
  · exact h1
  · exact h2

theorem mix_all {E F : Type*} {S : E → F → Prop} {u w : ℕ → E} {u' w' : ℕ → F} (h : ∀ j, S (u j) (u' j))
    (h' : ∀ j, S (w j) (w' j)) (n : ℕ) : S (mix u w n) (mix u' w' n) := by
  unfold mix; split_ifs
  · exact h _
  · exact h' _

theorem Track.mix (g : Track c P x t m) (g' : Track c P' x' t m) : Track c (mix P P') (mix x x') t m where
  scale := tendsto_atTop.2 fun b => mix_ev (S := fun p (_ : ℝ) => b ≤ p) (u' := P) (w' := P')
    (g.scale.eventually_ge_atTop b) (g'.scale.eventually_ge_atTop b)
  tree := g.tree
  apart := g.apart
  quiet := g.quiet
  node a := fun U hU => mix_ev (S := fun p y => finitePrimary y p (pairAreaUnit p) a ∈ U) (g.node a hU) (g'.node a hU)
  even i := mix_ev (S := Even i) (g.even i) (g'.even i)
  place := mix_all (S := fun (_ : ℝ) y => Nonempty (Placement y)) (u := P) (w := P') g.place g'.place
  seeds := mix_all (S := fun (_ : ℝ) (y : PalmSample) => ∀ q : SeedKey, y.2.1.2 q ∈ Ico (0:ℝ) 1) (u := P) (w := P') g.seeds g'.seeds
  real := mix_ev (S := fun p y => c.Realized y p m) g.real g'.real

/-- **The limit axes are a function of tree and marks.** -/
theorem limit_unique (g : Track c P x t m) (g' : Track c P' x' t m) {w w' : ChartScales}
    (h : Tendsto (fun j => finiteScales c (x j) (P j) m) atTop (𝓝 w))
    (h' : Tendsto (fun j => finiteScales c (x' j) (P' j) m) atTop (𝓝 w')) : w = w' := by
  obtain ⟨v, hv⟩ := (g.mix g').limit
  have e0 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have e1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have a0 : v = w := tendsto_nhds_unique (hv.comp e0) (h.congr fun n => by
    simp [P1819.mix])
  have a1 : v = w' := tendsto_nhds_unique (hv.comp e1) (h'.congr fun n => by
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [P1819.mix, h1, h2])
  exact a0.symm.trans a1

end CriticalFK.P1819
