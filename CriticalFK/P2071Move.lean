import CriticalFK.P2071Block
import CriticalFK.P2071Ring

/-! P2071: seeds near an exact cut. If the limit of a piece outside of the block misses a compact set at the exact cut, it does so for all near
seeds: sweeps and terminals stay outside of what the block fills, slices of rings move little with their ends, the others read no seed. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2071
open I01 P598 P1995

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

theorem mix_self (M : Set ℕ) (w : Seeds) : mix M w w = w := by
  funext key; unfold mix; split_ifs <;> rfl

theorem time_continuous (M : Set ℕ) (w₀ : Seeds) (l : List ℕ) (t : MosaicTime) : Continuous fun w => mosaicTime (mix M w₀ w, l) t := by
  cases t with
  | mark lo hi k =>
    simp only [mosaicTime, mix]
    split_ifs <;> fun_prop
  | _ => simp only [mosaicTime]; fun_prop

theorem cells_often {h i : ℕ} {m : MosaicMarks} (hn : (rawAt y h ω m i).Nonempty) : ∃ᶠ j in atTop, (retainedCell y.primary j ω h m i).Nonempty := by
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨u, hu⟩ := hn
  obtain ⟨u', hu'⟩ := closure_nonempty_iff.1 ⟨u, mem_iInter.1 hu N⟩
  obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 hu'
  exact ⟨j, hj, u', h1⟩

/-- **Slices.** -/
theorem slice_moves {h : ℕ} {l : List ℕ} {w₀ : Seeds} {M : Set ℕ} {C : Set ST1.Sphere} (hC : IsCompact C) {i : ℕ} {r : MosaicRequest}
    (hr : (mosaicRequests h)[i]? = some r) (hs : Slice r) (hb : ∀ t ∈ r.times, t.Interior (w₀, l)) (hn : (rawAt y h ω (w₀, l) i).Nonempty)
    (hd : Disjoint C (rawAt y h ω (w₀, l) i)) {w₁ : Seeds} (T : Typical y (ω, (w₁, l))) (hl : P1311.Legal y.primary ω (w₁, l) h) :
    ∀ᶠ w in 𝓝 w₀, Disjoint C (rawAt y h ω (mix M w₀ w, l) i) := by
  obtain ⟨ε, hε, h1⟩ := avoid (x := y) (ω := ω) (m := (w₀, l)) (h := h) (S := {i}) hC fun i' hi' _ => by rw [mem_singleton_iff.1 hi']; exact hd
  obtain ⟨δ, hδ, h2⟩ := slice_near (m₀ := (w₀, l)) T.seen T.fit hl rfl hr hs hb
    ((cells_often hn).mono fun j hj => by rw [cell_eq hr] at hj; exact image_nonempty.1 hj) (half_pos hε)
  have h3 : ∀ᶠ w in 𝓝 w₀, ∀ t ∈ {t | t ∈ r.times}, |mosaicTime (mix M w₀ w, l) t - mosaicTime (w₀, l) t| < δ :=
    (eventually_all_finite (List.finite_toSet r.times)).2 fun t _ => by
      have := Metric.tendsto_nhds.1 ((time_continuous M w₀ l t).tendsto w₀) δ hδ
      simpa only [mix_self, Real.dist_eq] using this
  filter_upwards [h3] with w hw
  refine (P591.disjoint_upperLimit_iff _ C hC).2 ⟨Metric.thickening (ε / 2) C, Metric.isOpen_thickening, Metric.self_subset_thickening (half_pos hε) _, ?_⟩
  filter_upwards [h1, h2 (mix M w₀ w, l) rfl hw] with j g1 g2
  rintro ⟨u, hu, hut⟩
  rw [cell_eq hr] at hu
  obtain ⟨v, hv, hdv⟩ := g2 u hu
  exact near_out (g1 i rfl v (by rw [cell_eq hr]; exact hv)) hdv hut

/-- **Pieces outside of the block stay away from C** for seeds near the exact ones. -/
theorem piece_moves {h : ℕ} {l : List ℕ} {w₀ : Seeds} {M : Set ℕ} {I : Set ℕ} {C : Set ST1.Sphere} (hC : IsCompact C)
    (hcov : ∀ u, ∃ i < (mosaicRequests h).length, u ∈ rawAt y h ω (w₀, l) i)
    (hsame : ∀ w, ∀ i ∈ I, rawAt y h ω (mix M w₀ w, l) i = rawAt y h ω (w₀, l) i)
    (hdis : ∀ i < (mosaicRequests h).length, i ∉ I → Disjoint C (rawAt y h ω (w₀, l) i))
    (hne : ∀ i r, (mosaicRequests h)[i]? = some r → Slice r → (rawAt y h ω (w₀, l) i).Nonempty)
    (hb : ∀ r ∈ mosaicRequests h, ∀ t ∈ r.times, t.Interior (w₀, l)) {i : ℕ} (hi : i < (mosaicRequests h).length) (hI : i ∉ I) :
    ∀ᶠ w in 𝓝 w₀, ∀ c : FiniteChartCode, c.key.requests = h → Typical y (ω, (mix M w₀ w, l)) → P1824.Real y c (ω, (mix M w₀ w, l)) →
      Disjoint C (rawAt y h ω (mix M w₀ w, l) i) := by
  have hr := List.getElem?_eq_getElem hi
  generalize (mosaicRequests h)[i] = r at hr
  have still (h0 : r.times = []) : ∀ w, rawAt y h ω (mix M w₀ w, l) i = rawAt y h ω (w₀, l) i := fun w => by
    unfold rawAt
    congr 1; funext j
    rw [cell_eq hr, cell_eq hr, piece_congr (m := (mix M w₀ w, l)) (m' := (w₀, l)) _ _ _ rfl i (by rw [h0]; simp)]
  have solid (hs : P1824.Solid r) : ∀ w, ∀ c : FiniteChartCode, c.key.requests = h → Typical y (ω, (mix M w₀ w, l)) →
      P1824.Real y c (ω, (mix M w₀ w, l)) → Disjoint C (rawAt y h ω (mix M w₀ w, l) i) := by
    rintro w c rfl T hR
    let F : Set ST1.Sphere := ⋃ i' ∈ {i' | i' < (mosaicRequests c.key.requests).length ∧ i' ∉ I}, rawAt y c.key.requests ω (w₀, l) i'
    have hF : IsClosed F := ((finite_Iio (mosaicRequests c.key.requests).length).subset fun _ h => h.1).isClosed_biUnion fun i' _ => rawAt_closed _ _
    have hCF : C ⊆ Fᶜ := fun u hu hF => by
      obtain ⟨i', h1, h2⟩ := mem_iUnion₂.1 hF
      exact disjoint_left.1 (hdis i' h1.1 h1.2) hu h2
    refine Disjoint.mono_left hCF (solid_apart (c := c) T.sample T.quiet hR T.side
      (T.limits _ (Eventually.mono hR fun j hj => hj.1)) hr hs hI hF.isOpen_compl fun u hu => ?_)
    obtain ⟨i', h1, h2⟩ := hcov u
    have h3 : i' ∈ I := by
      by_contra h3
      exact hu (mem_iUnion₂.2 ⟨i', ⟨h1, h3⟩, h2⟩)
    refine mem_iUnion₂.2 ⟨i', h3, ?_⟩
    rw [← hsame w i' h3] at h2
    exact h2
  have slice (hs : Slice r) : ∀ᶠ w in 𝓝 w₀, ∀ c : FiniteChartCode, c.key.requests = h → Typical y (ω, (mix M w₀ w, l)) →
      P1824.Real y c (ω, (mix M w₀ w, l)) → Disjoint C (rawAt y h ω (mix M w₀ w, l) i) := by
    by_cases hex : ∃ w, ∃ c : FiniteChartCode, c.key.requests = h ∧ Typical y (ω, (mix M w₀ w, l)) ∧ P1824.Real y c (ω, (mix M w₀ w, l))
    · obtain ⟨w₁, c, rfl, T, hR⟩ := hex
      have hl : P1311.Legal y.primary ω (mix M w₀ w₁, l) c.key.requests := Eventually.mono hR fun j hj => hj.1.2.1
      exact (slice_moves hC hr hs (hb r (List.mem_of_getElem? hr)) (hne i r hr hs) (hdis i hi hI) T hl).mono fun w hw _ _ _ _ => hw
    · exact .of_forall fun w c h1 h2 h3 => absurd ⟨w, c, h1, h2, h3⟩ hex
  cases r with
  | sweep => exact .of_forall (solid trivial)
  | terminal => exact .of_forall (solid trivial)
  | chunk => exact slice trivial
  | central => exact slice trivial
  | _ => exact .of_forall fun w _ _ _ _ => by rw [still rfl w]; exact hdis i hi hI

end CriticalFK.P2071
#print axioms CriticalFK.P2071.piece_moves
