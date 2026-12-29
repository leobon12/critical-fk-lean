import CriticalFK.P369Geometry

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P369
open S17

lemma protected_mono {Ω O W} {E : PassageData Ω O W} {ω : Ω}
    {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)} {K L : Set O} {x y : O}
    (h : Protected E ω r w K x y) (hL : IsCompact L) (hKL : K ⊆ L) :
    Protected E ω r w L x y :=
  ⟨h.1, hL, hKL h.2.2.1, hKL h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun V hV hLV => h.2.2.2.2.2.2.2 V hV (hKL.trans hLV)⟩

lemma edgeMesh_endpoint_bound {Ω O W} {E : PassageData Ω O W} (hE : E.WalkLaws)
    {ω : Ω} {j : ℕ} {w : W j} (hw : E.available ω j w)
    {ε : ℝ} (he : EdgeMeshAt E ω j ε) :
    dist (E.draw ω j w 0) (E.draw ω j w 1) ≤ (E.edges ω j w : ℝ) * ε := by
  have hv := hE ω j w hw
  rw [← hv.1, ← hv.2.1]
  refine (dist_le_range_sum_dist (E.vertex ω j w) (E.edges ω j w)).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (E.edges ω j w), ε := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hh := hv.2.2.1 i (i + 1) (Nat.le_succ _) hi'
      have hh' := he w hw i hi' 0 1
      simpa only [hh.2.2.1, hh.2.2.2.1] using hh'
    _ = _ := by simp

lemma edges_tendsto_of_ne {Ω O W} {E : PassageData Ω O W} (hE : E.WalkLaws)
    {ω : Ω} (hmesh : VanishingEdgeMesh E ω)
    {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)} {K : Set O} {x y : O}
    (hp : Protected E ω r w K x y) (hxy : x ≠ y) :
    Tendsto (fun n => E.edges ω (r n) (w n)) atTop atTop := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have ht := hp.2.2.2.2.2.1.dist hp.2.2.2.2.2.2.1
  apply tendsto_atTop.mpr
  intro M
  let ε : ℝ := dist x y / (2 * ((M : ℝ) + 1))
  have hε : 0 < ε := by positivity
  filter_upwards [hp.1.tendsto_atTop.eventually (hmesh ε hε),
    ht.eventually (lt_mem_nhds (show dist x y / 2 < dist x y by linarith))] with n hn hn'
  by_contra h
  have hM : E.edges ω (r n) (w n) ≤ M := (not_le.mp h).le
  have hbound := edgeMesh_endpoint_bound hE (hp.2.2.2.2.1 n) hn
  have hcast : (E.edges ω (r n) (w n) : ℝ) ≤ M := by exact_mod_cast hM
  have hsmall : (M : ℝ) * ε < dist x y / 2 := by
    dsimp [ε]
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
    field_simp
    nlinarith
  have := (mul_le_mul_of_nonneg_right hcast hε.le).trans_lt hsmall
  linarith

lemma vertex_array_subsequence {Ω O W} {E : PassageData Ω O W}
    (hE : E.WalkLaws) {ω : Ω} {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)}
    {K A L : Set O} {x y : O} (hp : Protected E ω r w K x y)
    (hA : IsOpen A) (hKA : K ⊆ A) (hAL : A ⊆ L) (hL : IsCompact L)
    {m : ℕ} (a : ℕ → Fin (m + 1) → ℕ)
    (ha : ∀ n i, a n i ≤ E.edges ω (r n) (w n)) :
    ∃ v : Fin (m + 1) → O, (∀ i, v i ∈ L) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i,
        Tendsto (fun n => E.vertex ω (r (s n)) (w (s n)) (a (s n) i)) atTop (𝓝 (v i)) := by
  have he : ∀ᶠ n in atTop, ∀ i, E.vertex ω (r n) (w n) (a n i) ∈ L := by
    filter_upwards [hp.2.2.2.2.2.2.2 A hA hKA] with n hn i
    exact hAL (hn (vertex_in_range hE (hp.2.2.2.2.1 n) (ha n i)))
  obtain ⟨v, hv, s, hs, ht⟩ :=
    (isCompact_pi_infinite (fun _ : Fin (m + 1) => hL)).tendsto_subseq' he.frequently
  exact ⟨v, hv, s, hs, fun i => ht.apply_nhds i⟩

end CriticalFK.P369
