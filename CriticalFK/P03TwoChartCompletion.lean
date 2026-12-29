import CriticalFK.P03SphereExtension

/-! A second regular chart supplies the diameter estimate at the old marks. -/
noncomputable section
open Set Filter Topology UniformSpace IGBlueprint
open LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P03

theorem two_chart_shrinking {Y Z S : Type*} [MetricSpace Y] [MetricSpace Z]
    [TopologicalSpace S] (j : Y → S) (k : Z → S)
    (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (hcover : range j ∪ range k = univ)
    (hagree : ∀ (x y : Y) (u v : Z), j x = k u → j y = k v →
      dist x y ≤ dist u v) : ShrinkingDiameters j := by
  intro p ε hε
  have hp : p ∈ range j ∪ range k := hcover.symm ▸ mem_univ p
  rcases hp with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · refine ⟨j '' Metric.ball x (ε / 2),
      (hj.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨x, Metric.mem_ball_self (half_pos hε), rfl⟩, ?_⟩
    intro a b ha hb
    obtain ⟨a', ha', hea⟩ := ha
    obtain ⟨b', hb', heb⟩ := hb
    have ea : a' = a := hj.injective hea
    have eb : b' = b := hj.injective heb
    subst a'
    subst b'
    have h₁ := Metric.mem_ball.mp ha'
    have h₂ := Metric.mem_ball.mp hb'
    have h₃ := dist_triangle a x b
    rw [dist_comm x b] at h₃
    linarith
  · refine ⟨k '' Metric.ball z (ε / 2),
      (hk.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨z, Metric.mem_ball_self (half_pos hε), rfl⟩, ?_⟩
    intro a b ha hb
    obtain ⟨u, hu, he₁⟩ := ha
    obtain ⟨v, hv, he₂⟩ := hb
    have h₁ := Metric.mem_ball.mp hu
    have h₂ := Metric.mem_ball.mp hv
    have h₃ := dist_triangle u z v
    rw [dist_comm z v] at h₃
    exact (hagree a b u v he₁.symm he₂.symm).trans_lt (by linarith)

theorem two_chart_sphere_extension {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    (j : Y → ST2.Sphere) (k : Z → ST2.Sphere)
    (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (hden : DenseRange j) (hfin : (range j)ᶜ.Finite)
    (hcover : range j ∪ range k = univ)
    (hagree : ∀ (x y : Y) (u v : Z), j x = k u → j y = k v →
      dist x y ≤ dist u v) (hY : IsLengthSpace Y) :
    ∃ c : ST2.SphereDistance, ST2.CompletionAddsMarks c ∧
      ∀ x y : Y, ENNReal.ofReal (c (j x, j y)) = edist x y :=
  sphere_extension_of_dense_length j hj.isEmbedding hden hfin
    (two_chart_shrinking j k hj hk hcover hagree) hY

end CriticalFK.P03
