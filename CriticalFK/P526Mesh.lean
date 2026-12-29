import CriticalFK.P526Contact
import CriticalFK.P589NullCopy
import CriticalFK.I01StatementsMetric

/-! P526: the triangles of the normalized maps become small, vertices become dense (P8.5, p. 150). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The map at this sample point. -/
def samp (x : SpatialData Ω) (ω : Ω) (j : ℕ) : S19.FiniteSample (x.index j) := (x.finite j ω).1

/-- All triangles are small in the normalized drawings of this sample point. -/
def FlagFine (x : SpatialData Ω) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ (t : ST1.Flag (S19.size (x.index j))) (p q : ST1.Triangle),
    dist (place (samp x ω j) (ST1.flagInclusion _ t p))
      (place (samp x ω j) (ST1.flagInclusion _ t q)) < ε

theorem flagFine_ae (hP : P8_5) (x : SpatialData Ω) (hx : IsCommonExtraction x) :
    ∀ᵐ ω ∂x.law, FlagFine x ω := by
  filter_upwards [hP.1 Ω x hx, hx.1.2.2.2.2.2] with ω hc hs ε hε
  have huc : UniformContinuous (S16.prescribedNormalization (x.marks ω)) :=
    CompactSpace.uniformContinuous_of_continuous (Homeomorph.continuous _)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp huc (ε / 3) (by linarith)
  have hu := Metric.tendstoUniformly_iff.mp hc.1 (ε / 3) (by linarith)
  filter_upwards [hu, hs.2.1 δ hδ] with j hj hm t p q
  have key : ∀ z, place (samp x ω j) z = x.coordinate ω j (x.placement ω j z) := by
    intro z
    refine Eq.trans ?_ (P589.coordinate_exact x ω j _).symm
    refine (P508.placement_apply _ _ _).trans ?_
    exact congrArg _ ((x.placement ω j).symm_apply_apply z).symm
  rw [key, key]
  have h1 := hj (x.placement ω j (ST1.flagInclusion _ t p))
  have h2 := hj (x.placement ω j (ST1.flagInclusion _ t q))
  have h3 := hd (hm t p q)
  rw [dist_comm] at h1
  refine (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add h1 h3) h2).trans_eq ?_)
  ring

theorem location_flag {n : ℕ} (s : S19.FiniteSample n) (t : ST1.Flag (S19.size n)) :
    S19.location s t.1 = place s (ST1.flagInclusion _ t (ST1.triangleCorner 0)) := by
  rw [location_eq, P418.corner_flag]; rfl

theorem inclusion_surj {n : ℕ} (s : S19.FiniteSample n) (z : ST1.Sphere) :
    ∃ t p, place s (ST1.flagInclusion _ t p) = z := by
  obtain ⟨w, rfl⟩ := (place s).surjective z
  obtain ⟨⟨t, p⟩, rfl⟩ := Quotient.exists_rep w
  exact ⟨t, p, rfl⟩

theorem FlagFine.dense {x : SpatialData Ω} {ω : Ω} (h : FlagFine x ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : ST1.Sphere, ∃ u, dist z (loc x ω j u) < ε := by
  filter_upwards [h ε hε] with j hj z
  obtain ⟨t, p, rfl⟩ := inclusion_surj (samp x ω j) z
  refine ⟨t.1, ?_⟩
  change dist _ (S19.location (samp x ω j) t.1) < ε
  rw [location_flag]
  exact hj t p _

/-- The dart of the vertex which represents a point of the sphere. -/
def rep {n : ℕ} (s : S19.FiniteSample n) (z : ST1.Sphere) : S19.FiniteDart n :=
  siteDart n (blueRepresentative s z)

theorem numberedFlag_surj (n : ℕ) (t : ST1.Flag (ST4.size n)) :
    ∃ j < 4 * (n+1), numberedFlag n j = t := by
  obtain ⟨⟨⟨a, ha⟩, d⟩, e⟩ := t
  have ha' : a < n + 1 := ha
  refine ⟨4*a + 2*(if d then 1 else 0) + (if e then 1 else 0), ?_, ?_⟩
  · split_ifs <;> omega
  · have h1 : (4*a + 2*(if d then 1 else 0) + (if e then 1 else 0)) / 4 = a := by
      split_ifs <;> omega
    have h2 : (4*a + 2*(if d then 1 else 0) + (if e then 1 else 0)) / 2 % 2 =
        if d then 1 else 0 := by split_ifs <;> omega
    have h3 : (4*a + 2*(if d then 1 else 0) + (if e then 1 else 0)) % 2 =
        if e then 1 else 0 := by split_ifs <;> omega
    simp only [numberedFlag, dartOf, h1, h2, h3, Nat.mod_eq_of_lt ha']
    cases d <;> cases e <;> simp

theorem siteDart_flag (n : ℕ) (d : ST1.Dart (ST4.size n)) :
    siteDart n (4 * d.1.val + 2 * (if d.2 then 1 else 0)) = d := by
  obtain ⟨⟨a, ha⟩, d⟩ := d
  have ha' : a < n + 1 := ha
  have h1 : (4*a + 2*(if d then 1 else 0)) / 4 = a := by split_ifs <;> omega
  have h2 : (4*a + 2*(if d then 1 else 0)) / 2 % 2 = if d then 1 else 0 := by
    split_ifs <;> omega
  simp only [siteDart, dartOf, h1, h2, Nat.mod_eq_of_lt ha']
  cases d <;> simp

theorem rep_spec {n : ℕ} (s : S19.FiniteSample n) (z : ST1.Sphere) :
    ∃ t : ST1.Flag (S19.size n), t.1 = rep s z ∧
      ∃ p, place s (ST1.flagInclusion _ t p) = z := by
  have h : ∃ j, j < 4*(n+1) ∧ z ∈ range (fun q : ST1.Triangle =>
      ST4.uniformization (ST1.representative s.1).1 s.2
        (ST1.flagInclusion (ST1.representative s.1).1.val (numberedFlag n j) q)) := by
    obtain ⟨t, p, hp⟩ := inclusion_surj s z
    obtain ⟨j, hj, rfl⟩ := numberedFlag_surj n t
    refine ⟨j, hj, p, ?_⟩
    rw [← hp]; unfold place; rw [P508.placement_apply]
  refine ⟨numberedFlag n (Nat.find h), ?_, ?_⟩
  · exact (siteDart_flag n _).symm.trans (congrArg (fun j => siteDart n
      (4 * (numberedFlag n j).1.1.val + 2 * (if (numberedFlag n j).1.2 then 1 else 0)))
        (dite_eq_left h).symm)
  · obtain ⟨_, p, hp⟩ := Nat.find_spec h
    exact ⟨p, (P508.placement_apply _ _ _).trans hp⟩

theorem FlagFine.rep_near {x : SpatialData Ω} {ω : Ω} (h : FlagFine x ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : ST1.Sphere, dist (loc x ω j (rep (samp x ω j) z)) z < ε := by
  filter_upwards [h ε hε] with j hj z
  obtain ⟨t, ht, p, hp⟩ := rep_spec (samp x ω j) z
  change dist (S19.location (samp x ω j) _) z < ε
  rw [← ht, location_flag]
  have := hj t (ST1.triangleCorner 0) p
  rwa [hp] at this

end CriticalFK.P526
