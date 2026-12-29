import CriticalFK.P2142Stretch
import CriticalFK.P2142Finite

/-! P2142: the statements of `P2142Stretch` for all large sizes: for every step and every point (`gone_near`), for the last survivor (`stay_near`), and
for the tips of the explorations at the listed births (`tip_near`). -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open S08 I01 P1153 P1159 P1163 P560 P1696 P1471 P1374

/-- What fails again and again fails at some ultrafilter. -/
theorem ultra {Q : ℕ → Prop} (h : ¬ ∀ᶠ j in atTop, Q j) : ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧ ∀ᶠ j in (V : Filter ℕ), ¬ Q j := by
  have this := frequently_mem_iff_neBot.1 (not_eventually.1 h)
  exact ⟨@Ultrafilter.of _ (atTop ⊓ 𝓟 {j | ¬ Q j}) this, (@Ultrafilter.of_le _ _ this).trans inf_le_left,
    ((@Ultrafilter.of_le _ _ this).trans inf_le_right) (mem_principal_self _)⟩

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {m : MosaicMarks}
  {E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} {w v : S12.PrimaryNode} {l : S12.Address}
  {f : ℕ → ℕ} {θ : ℝ≥0} {κ : ℕ → ℕ} {I : ℕ → ℕ → ℕ} {τ : ℕ → ℝ≥0} {L : Set ℕ}

/-- The cells of the children which are not listed are near the sets of their stretches. -/
def Kids (x : ℕ → PalmSample) (H : ∀ j, Placement (x j)) (l : S12.Address) (κ : ℕ → ℕ) (τ : ℕ → ℝ≥0) (L : Set ℕ) (U : Set ℕ → Set ST3.Sphere) : Prop :=
  ∀ r ∉ L, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) (P873.child l (κ r)) = some d → ∀ y ∈ d.disk.cell,
    Nigh (U {i | i ∈ L ∧ τ i < τ r}) ε (H j y)

theorem kid_nigh {U : Set ℕ → Set ST3.Sphere} (hU : Kids x H l κ τ L U) {r : ℕ} (hr : r ∉ L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ q, ByKid x H (P873.child l (κ r)) (δ / 2) j q → Nigh (U {i | i ∈ L ∧ τ i < τ r}) δ q := by
  filter_upwards [hU r hr _ (half_pos hδ)] with j h q ⟨d, h1, y, h2, h3⟩
  obtain ⟨p, h4, h5⟩ := h d h1 y h2
  exact ⟨p, h4, (dist_triangle _ (H j y) _).trans_lt (by linarith)⟩

theorem gone_near (K : Line c P x t H m) (hR : P1587.Fine (seqData P x t H) ()) (T : Seat P x t H E w l v f θ κ I τ) (hL : L.Finite)
    {U : Set ℕ → Set ST3.Sphere} (hU : Kids x H l κ τ L U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ M, f j ≤ M → (∀ i ∈ L, I i j ≠ M) → ∀ y ∈ exploredCell (x j) l M (M + 1), Nigh (U {i | i ∈ L ∧ I i j < M}) δ (H j y) := by
  by_contra hne
  obtain ⟨V, hV, h⟩ := ultra hne
  have h1 : ∀ᶠ j in (V : Filter ℕ), ∃ q : ℕ × ST1.Sphere, (f j ≤ q.1 ∧ (∀ i ∈ L, I i j ≠ q.1) ∧ q.2 ∈ H j '' exploredCell (x j) l q.1 (q.1 + 1)) ∧
      ¬ Nigh (U {i | i ∈ L ∧ I i j < q.1}) δ q.2 := h.mono fun j hj => by
    push Not at hj
    obtain ⟨M, a1, a2, y, a3, a4⟩ := hj
    exact ⟨(M, H j y), ⟨a1, a2, y, a3, rfl⟩, a4⟩
  obtain ⟨q, hq⟩ := h1.choice
  obtain ⟨r, b1, b2, b3⟩ := gone K hR T hL hV (M := fun j => (q j).1) (z := fun j => (q j).2) (half_pos hδ) (hq.mono fun j h => h.1)
  obtain ⟨j, ⟨b4, b5⟩, b6, b7⟩ := ((b2.and b3).and (hq.and (hV (kid_nigh hU b1 hδ)))).exists
  exact b6.2 (b4 ▸ b7 _ b5)

theorem stay_near (K : Line c P x t H m) (hR : P1587.Fine (seqData P x t H) ()) (T : Seat P x t H E w l v f θ κ I τ) (hL : L.Finite)
    {U : Set ℕ → Set ST3.Sphere} (hU : Kids x H l κ τ L U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ M, ((L = ∅ ∧ M = f j) ∨ ∃ i ∈ L, (∀ i' ∈ L, I i' j ≤ I i j) ∧ M = I i j + 1) → ∀ z, requestState (x j) l M = some z →
      ∀ y ∈ z.disk.cell, Nigh (U L) δ (H j y) := by
  obtain ⟨F, s, hE, hs, hF, hF', hform⟩ := left_end K T hL
  by_contra hne
  obtain ⟨V, hV, h⟩ := ultra hne
  have h1 : ∀ᶠ j in (V : Filter ℕ), ∃ q : ST1.Sphere, (∃ y, requestState (x j) l (F j) = some y ∧ q ∈ H j '' y.disk.cell) ∧ ¬ Nigh (U L) δ q := by
    filter_upwards [h, hV hF'] with j hj h2
    push Not at hj
    obtain ⟨M, a1, z, a2, y, a3, a4⟩ := hj
    have hM : M = F j := by
      rcases hform with ⟨h0, rfl, -⟩ | ⟨i, hi, hFi, -⟩
      · rcases a1 with a1 | ⟨i, hi, -⟩
        · exact a1.2
        · exact absurd hi (h0 ▸ notMem_empty i)
      · rcases a1 with a1 | ⟨i', hi', h3, h4⟩
        · exact absurd hi (a1.1 ▸ notMem_empty i)
        · have h5 := h2 i' hi'
          have h6 := h3 i hi
          have h7 := hFi j
          omega
    exact ⟨H j y, ⟨z, hM ▸ a2, y, a3, rfl⟩, a4⟩
  obtain ⟨q, hq⟩ := h1.choice
  obtain ⟨r, b1, b2, b3⟩ := stay K hR T hL hV subset_rfl (diff_self) hE hs hF hF' (half_pos hδ) (hq.mono fun j h => h.1)
  obtain ⟨j, b5, b6, b7⟩ := (b3.and (hq.and (hV (kid_nigh hU b1 hδ)))).exists
  exact b6.2 (b2 ▸ b7 _ b5)

theorem tip_near (K : Line c P x t H m) (hR : P1587.Fine (seqData P x t H) ()) (T : Seat P x t H E w l v f θ κ I τ) (hL : L.Finite)
    {U : Set ℕ → Set ST3.Sphere} (hU : Kids x H l κ τ L U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ i ∈ L, ∀ z, requestState (x j) l (I i j) = some z → ∀ y ∈ activeEdgeTrace z,
      Nigh (U {i' | i' ∈ L ∧ I i' j < I i j}) δ (H j y) := by
  refine (eventually_all_finite hL).2 fun i hi => ?_
  obtain ⟨F, s, hE, hs, hF, hF', hform⟩ := left_end K T (hL.subset (fun i' h => h.1 : {i' | i' ∈ L ∧ τ i' < τ i} ⊆ L))
  have hsi : s < τ i := by
    rcases hform with ⟨-, -, rfl⟩ | ⟨i', hi', -, rfl⟩
    · exact T.late i
    · exact hi'.2
  obtain ⟨n', hn'⟩ := P1640.name_exists (fun a => P1160.present_all hR.good a) hR.requests l
  have hn' : ∀ᶠ j in atTop, mosaicCaller (x j) n' = finiteCaller (x j) l := hn'
  have hlt : ∀ᶠ j in atTop, F j < I i j := lt_ev K.good.base tendsto_id (hE.tendsto K.good.base T.node) (at_tendsto K.good.base T.node (T.at' i)) (NNReal.coe_lt_coe.2 hsi)
  have hord : ∀ᶠ j in atTop, ∀ i' ∈ L, ¬ τ i' < τ i → I i j ≤ I i' j := (eventually_all_finite hL).2 fun i' _ => by
    by_cases h : τ i' < τ i
    · exact .of_forall fun j h' => absurd h h'
    · exact (T.mono K (not_lt.1 h)).mono fun j hj _ => hj
  filter_upwards [hn', hlt, hF, hF', hord, gone_near K hR T hL hU (half_pos hδ), hR.flags (δ / 4) (by positivity)] with j a1 a2 a3 a4 a5 a6 a7 z hz y hy
  obtain ⟨y', b1, i', e, b2, b3, b4⟩ := P1376.touch_run a1 a2 ((P873.state_same a1 _).trans hz)
  have b5 : ∀ i'' ∈ L, I i'' j ≠ i' ∧ (I i'' j < i' ↔ I i'' j < I i j) := fun i'' h => by
    by_cases h' : τ i'' < τ i
    · have := a4 i'' ⟨h, h'⟩
      omega
    · have := a5 i'' h h'
      omega
  obtain ⟨p, b6, b7⟩ := a6 i' (a3.trans b2) (fun i'' h => (b5 i'' h).1) y' ⟨i', e, le_rfl, Nat.lt_succ_self _, b4⟩
  have hset : {i'' | i'' ∈ L ∧ I i'' j < i'} = {i'' | i'' ∈ L ∧ I i'' j < I i j} := by
    ext i''; exact and_congr_right fun h => (b5 i'' h).2
  have b8 := P873.active_small (H j) (η := δ / 4) (δ := δ / 2) (by linarith) a7 z _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ b1)
  exact ⟨p, hset ▸ b6, (dist_triangle _ (H j y') _).trans_lt (by linarith)⟩

end CriticalFK.P2142
#print axioms CriticalFK.P2142.gone_near
#print axioms CriticalFK.P2142.stay_near
#print axioms CriticalFK.P2142.tip_near
