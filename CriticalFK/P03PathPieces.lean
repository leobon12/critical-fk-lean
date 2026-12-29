import CriticalFK.P03Definitions
import Mathlib.Topology.Order.Compact

noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

variable {X : Type*} [MetricSpace X]

/-- A parametrized piece, in either orientation, joins two points of a path
at cost at most its entire length. No injectivity of the path is used. -/
theorem join_on_path {a b u v : X} (β : Path a b)
    (hu : u ∈ range β) (hv : v ∈ range β) :
    ∃ δ : Path u v, range δ ⊆ range β ∧ pathLength δ ≤ pathLength β := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hv
  have forward (s t : unitInterval) (hst : s ≤ t) :
      ∃ δ : Path (β s) (β t), range δ ⊆ range β ∧ pathLength δ ≤ pathLength β := by
    obtain ⟨δ, hlen, him⟩ := exists_path_of_curve (P := β.extend)
      (show (s : ℝ) ≤ t from hst) β.continuous_extend.continuousOn
    refine ⟨δ.cast (by simp) (by simp), ?_, ?_⟩
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := him hx
      rw [← β.extend_range]
      exact mem_range_self r
    · change pathLength δ ≤ pathLength β
      rw [hlen]
      exact curveLength_mono β.extend s.2.1 t.2.2
  rcases le_total s t with hst | hts
  · exact forward s t hst
  · obtain ⟨δ, hδ, hlen⟩ := forward t s hts
    refine ⟨δ.symm, ?_, (pathLength_symm δ).trans_le hlen⟩
    rintro _ ⟨r, rfl⟩
    exact hδ ⟨_, rfl⟩

/-- First and last visits to one point. -/
theorem first_last_visit {x y p : X} (γ : Path x y) (hp : p ∈ range γ) :
    ∃ a b : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ a ≤ b ∧
      γ.extend a = p ∧ γ.extend b = p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ.extend t = p → a ≤ t ∧ t ≤ b) := by
  let T := Icc (0 : ℝ) 1 ∩ γ.extend ⁻¹' {p}
  have hT : IsCompact T := isCompact_Icc.inter_right
    (isClosed_singleton.preimage γ.continuous_extend)
  have hn : T.Nonempty := by
    obtain ⟨t, ht⟩ := hp
    exact ⟨t, t.2, by simpa using ht⟩
  obtain ⟨a, ha⟩ := hT.exists_isLeast hn
  obtain ⟨b, hb⟩ := hT.exists_isGreatest hn
  exact ⟨a, b, ha.1.1, hb.1.1, ha.2 hb.1, ha.1.2, hb.1.2,
    fun t ht htp => ⟨ha.2 ⟨ht, htp⟩, hb.2 ⟨ht, htp⟩⟩⟩

/-- Surgery around a point, with explicit preservation of an arbitrary forbidden
set `G`. The separating path can be nonsimple. -/
theorem bypass_one {x y p z : X} (γ : Path x y) (β : Path z z)
    (G : Set X) (hγ : ∀ t, γ t ∉ G) (hβ : range β ⊆ (insert p G)ᶜ)
    (hx : ∀ δ : Path x p, ∃ t, δ t ∈ range β)
    (hy : ∀ δ : Path y p, ∃ t, δ t ∈ range β) :
    ∃ δ : Path x y, (∀ t, δ t ∉ insert p G) ∧
      pathLength δ ≤ pathLength γ + pathLength β := by
  by_cases hp : p ∈ range γ
  swap
  · refine ⟨γ, ?_, le_add_of_nonneg_right bot_le⟩
    intro t ht
    rcases ht with ht | ht
    · exact hp ⟨t, ht⟩
    · exact hγ t ht
  obtain ⟨a, b, ha, hb, hab, hpa, hpb, htimes⟩ := first_last_visit γ hp
  obtain ⟨pre, -, hpre⟩ := exists_path_of_curve (P := γ.extend) ha.1
    γ.continuous_extend.continuousOn
  obtain ⟨post, -, hpost⟩ := exists_path_of_curve (P := γ.extend) hb.2
    γ.continuous_extend.continuousOn
  obtain ⟨s, hs⟩ := hx (pre.cast (by simp) hpa.symm)
  obtain ⟨t, ht⟩ := hy (post.symm.cast (by simp) hpb.symm)
  obtain ⟨u, hu, heu⟩ := hpre ⟨s, rfl⟩
  obtain ⟨v, hv, hev⟩ := hpost ⟨unitInterval.symm t, rfl⟩
  have huK : γ.extend u ∈ range β := heu ▸ hs
  have hvK : γ.extend v ∈ range β := hev ▸ ht
  have hu0 : 0 ≤ u := hu.1
  have hv1 : v ≤ 1 := hv.2
  have hua : u < a := lt_of_le_of_ne hu.2 (by
    intro he; apply (hβ huK); simp [he, hpa])
  have hbv : b < v := lt_of_le_of_ne hv.1 (by
    intro he; apply (hβ hvK); simp [← he, hpb])
  have huv : u ≤ v := hua.le.trans (hab.trans hbv.le)
  obtain ⟨P, hPlen, hPim⟩ := exists_path_of_curve (P := γ.extend) hu0
    γ.continuous_extend.continuousOn
  obtain ⟨Q, hQlen, hQim⟩ := exists_path_of_curve (P := γ.extend) hv1
    γ.continuous_extend.continuousOn
  obtain ⟨B, hBim, hBlen⟩ := join_on_path β huK hvK
  let δ : Path x y := ((P.trans B).trans Q).cast (by simp) (by simp)
  have hout (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hnot : r < a ∨ b < r) :
      γ.extend r ∉ insert p G := by
    intro h
    rcases h with h | h
    · have hh := htimes r hr h
      rcases hnot with hnot | hnot <;> linarith
    · exact hγ ⟨r, hr⟩ (by simpa only [Path.extend_apply _ hr] using h)
  have hP : ∀ t, P t ∉ insert p G := by
    intro t
    obtain ⟨r, hr, he⟩ := hPim ⟨t, rfl⟩
    rw [← he]
    exact hout r ⟨hr.1, hr.2.trans (hua.le.trans ha.2)⟩ (Or.inl (hr.2.trans_lt hua))
  have hQ : ∀ t, Q t ∉ insert p G := by
    intro t
    obtain ⟨r, hr, he⟩ := hQim ⟨t, rfl⟩
    rw [← he]
    exact hout r ⟨(hb.1.trans hbv.le).trans hr.1, hr.2⟩ (Or.inr (hbv.trans_le hr.1))
  refine ⟨δ, ?_, ?_⟩
  · intro t
    change (P.trans B).trans Q t ∉ insert p G
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · exact hP _
      · exact hβ (hBim (mem_range_self _))
    · exact hQ _
  · change pathLength ((P.trans B).trans Q) ≤ _
    rw [pathLength_trans, pathLength_trans, hPlen, hQlen]
    have hpieces : curveLength γ.extend 0 u + curveLength γ.extend v 1 ≤ pathLength γ := by
      calc
        _ ≤ curveLength γ.extend 0 u +
            (curveLength γ.extend u v + curveLength γ.extend v 1) := by
          gcongr; exact le_add_of_nonneg_left bot_le
        _ = pathLength γ := by
          rw [curveLength_add _ huv hv1, curveLength_add _ hu0 (huv.trans hv1)]
          rfl
    calc
      _ = (curveLength γ.extend 0 u + curveLength γ.extend v 1) + pathLength B := by ac_rfl
      _ ≤ pathLength γ + pathLength β := add_le_add hpieces hBlen

end CriticalFK.P03
