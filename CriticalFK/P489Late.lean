import CriticalFK.P489Follow

/-! P489: the values at the vertices of the frontiers, along subsequences and at late times. -/
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {V : Vals T ω L}

theorem ev_map {𝒰 : Ultrafilter ℕ} {r : ℕ → ℕ} {Q : ℕ → Prop} (h : ∀ᶠ k in 𝒰, Q (r k)) : ∀ᶠ n in 𝒰.map r, Q n := h

theorem tend_map {α : Type*} {𝒰 : Ultrafilter ℕ} {r : ℕ → ℕ} {l : Filter α} {f g : ℕ → α} (h : ∀ k, f (r k) = g k) (hg : Tendsto g 𝒰 l) :
    Tendsto f (𝒰.map r) l := by
  rw [Ultrafilter.coe_map]; exact tendsto_map'_iff.2 (hg.congr fun k => (h k).symm)

/-- Proposed labels of a subsequence, along an ultrafilter. -/
theorem posAt_of_proposed {r : ℕ → ℕ} (hr : StrictMono r) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {i o z}
    (h : Proposed T ω (L.sub r) i o z) : ∃ t p b h, PosAt T ω L (𝒰.map r) (fun n => i (invFun r n)) (fun n => o (invFun r n)) t p b h ∧
      z = Bstate (T.branch ω) (cs b) t p h := by
  obtain ⟨t, p, b, h, life, post, nonneg, le, valid, time, height, ⟨c, hc, side⟩, rfl⟩ := h
  have hi : ∀ k, invFun r (r k) = k := leftInverse_invFun hr.injective
  refine ⟨t, p, b, h, ⟨life, post, nonneg, le, ?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ev_map ((Eventually.filter_mono h𝒰 valid).mono fun k hk => ?_)
    simp only [hi]; exact hk
  · refine tend_map (fun k => ?_) (time.mono_left h𝒰)
    simp only [hi]; rfl
  · refine tend_map (fun k => ?_) (height.mono_left h𝒰)
    simp only [hi]; rfl
  · have h1 : Tendsto (fun k => hs L (r k) b (i k)) 𝒰 (𝓝 (stateHeight (T.path ω) (cs b) t p)) := by
      refine (side.mono_left h𝒰).congr' ((Eventually.filter_mono h𝒰 hc).mono fun k hk => ?_)
      exact (hs_eq (n := r k) (i := i k) hk b).symm
    refine tend_map (fun k => ?_) h1
    simp only [hi]

/-- **Values at proposed occurrences.** -/
theorem follow (hL : Level T ω L) (hC : Consistent T ω L) {r : ℕ → ℕ} (hr : StrictMono r) {i o}
    (a : ∀ n, DiskDart (L.x (r n)).1.2) {z} (h : Proposed T ω (L.sub r) i o z)
    (ha : ∀ᶠ n in atTop, OccAt (L.x (r n)) (L.split (r n)) (L.word (r n)) (i n) (o n) (a n)) :
    Tendsto (fun n => V.f (r n) (a n)) atTop (𝓝 z) := by
  rw [tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  have hi : ∀ k, invFun r (r k) = k := leftInverse_invFun hr.injective
  have h𝒱 : ((𝒰.map r : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := hr.tendsto_atTop.mono_left h𝒰
  obtain ⟨t, p, b, h, A, rfl⟩ := posAt_of_proposed hr h𝒰 h
  have hx : ∀ k, V.f (r (invFun r (r k))) (a (invFun r (r k))) = V.f (r k) (a k) := fun k => congrArg (fun m => V.f (r m) (a m)) (hi k)
  have B := V.star hL hC h𝒱 A (x := fun n => V.f (r (invFun r n)) (a (invFun r n))) (ev_map ((Eventually.filter_mono h𝒰 ha).mono fun k hk => by
    refine ⟨a k, ?_, hx k⟩
    simp only [hi]; exact hk))
  rw [Ultrafilter.coe_map] at B
  exact (tendsto_map'_iff.1 B).congr hx

/-- **Values at late times.** -/
theorem ends (hL : Level T ω L) {ε : ℝ} (hε : 0 < ε) : ∃ H : ℝ≥0, (H : ℝ≥0∞) < (T.path ω).1 ∧ ∀ᶠ n in atTop, ∀ (i : ℕ) o a,
    (H : ℝ) * F05.peelingTime (L.size n) ≤ i → Occ L n i o a →
    dist (V.f n a) ((T.branch ω).parent.chart (T.branch ω).parent.target) < ε := by
  by_contra hcon
  have hb : LabelInput (T.branch ω) := hL.2.2.2.1.2.2.1
  have hf : 0 < fin T ω := by
    rw [← ENNReal.coe_lt_coe, fin_coe hL]; exact hb.1.1
  obtain ⟨u, -, hu2, hu3⟩ := exists_seq_strictMono_tendsto' hf
  have h1 : ∀ k, ∃ᶠ n in atTop, ∃ (i : ℕ) (o : Occurrence) (a : DiskDart (L.x n).1.2), (u k : ℝ) * F05.peelingTime (L.size n) ≤ i ∧ Occ L n i o a ∧
      ε ≤ dist (V.f n a) ((T.branch ω).parent.chart (T.branch ω).parent.target) := by
    intro k hk
    refine hcon ⟨u k, by rw [← fin_coe hL]; exact_mod_cast (hu2 k).2, hk.mono fun n hn i o a h2 h3 => ?_⟩
    by_contra h4
    exact hn ⟨i, o, a, h2, h3, not_lt.1 h4⟩
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently h1
  choose i o a hi ho hd using hbad
  have hinv : ∀ k, invFun φ (φ k) = k := leftInverse_invFun hφ.injective
  have h𝒰 : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h𝒱 : (((hyperfilter ℕ).map φ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := hφ.tendsto_atTop.mono_left h𝒰
  have hls : LateS T ω L ((hyperfilter ℕ).map φ) (fun n => i (invFun φ n)) := by
    intro H hH
    have h2 : H < fin T ω := by rw [← ENNReal.coe_lt_coe, fin_coe hL]; exact hH
    refine ev_map ((Eventually.filter_mono h𝒰 (hu3.eventually (lt_mem_nhds h2))).mono fun k hk => ?_)
    simp only [hinv]
    refine lt_of_lt_of_le (NNReal.coe_lt_coe.2 hk) ?_
    exact (le_div_iff₀ (P165.time_pos (size_one hL _))).2 (hi k)
  have hx : ∀ k, V.f (φ (invFun φ (φ k))) (a (invFun φ (φ k))) = V.f (φ k) (a k) := fun k => congrArg (fun m => V.f (φ m) (a m)) (hinv k)
  have B := V.late hL h𝒱 hls (x := fun n => V.f (φ (invFun φ n)) (a (invFun φ n))) (ev_map (.of_forall fun k => by
    obtain ⟨m, k1, -, k2⟩ := V.home_val (ho k)
    refine ⟨m, ?_, ?_⟩
    · simp only [hinv]; exact k1
    · rw [hx k]; exact k2))
  rw [Ultrafilter.coe_map] at B
  have B := (tendsto_map'_iff.1 B).congr hx
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 B) ε hε).exists
  exact absurd (hd k) (not_le.2 hk)

end CriticalFK.P489
