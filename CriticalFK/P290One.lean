import CriticalFK.P290Trans

/-! P290, 16: a rare kind of beads is rare among the pieces of one cut disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (lim2 near_lim)
open MoT.S13V (sumOf)

variable {γ : ℝ}

/-- A Borel function of the pieces of one bead with its curve. -/
def readB (γ : ℝ) (A : Set (Fin 1 → Curve)) (i : Fin 2) (f : Chain (Bead γ) → ℝ≥0∞) (x : Dec hWin 1) : ℝ≥0∞ :=
  if x.2 ∈ A then f (sector γ i (RawChain.single x)) else 0

theorem measurable_readB {A : Set (Fin 1 → Curve)} (hA : MeasurableSet A) (hg : ∀ c ∈ A, Good (c 0)) (i : Fin 2) {f : Chain (Bead γ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (readB γ A i f) := by
  have h1 := S13C2.measurable_sector γ hA (fun c hc i => by rw [const_one c]; exact goodWalls_of (hg c hc) i) i
  have mA : MeasurableSet {x : Dec hWin 1 | x.2 ∈ A} := measurable_snd hA
  have h2 : ∀ x : {x : Dec hWin 1 // x.2 ∈ A}, S13C0.Labelled (RawChain.single x.1) ∧ ∀ j l h c, RawChain.single x.1 j = some (l, h, c) → c ∈ A := fun x =>
    ⟨S13C0.labelled_single _, fun j l h c e => by
      obtain ⟨-, e2⟩ := S13C0.single_eq e
      have : x.1.2 = c := congrArg Prod.snd e2
      exact this ▸ x.2⟩
  have h3 : Measurable fun x : {x : Dec hWin 1 // x.2 ∈ A} => f (sector γ i (RawChain.single x.1)) :=
    hf.comp (h1.comp ((RawChain.measurable_single.comp measurable_subtype_coe).subtype_mk (h := h2)))
  refine measurable_of_restrict_of_restrict_compl mA ?_ ?_
  · have e : {x : Dec hWin 1 | x.2 ∈ A}.domRestrict (readB γ A i f) = fun x => f (sector γ i (RawChain.single x.1)) := funext fun x => ite_eq_left x.2
    rw [e]; exact h3
  · have e : {x : Dec hWin 1 | x.2 ∈ A}ᶜ.domRestrict (readB γ A i f) = fun _ => 0 := funext fun x => ite_eq_right x.2
    rw [e]; exact measurable_const

/-- The main bead is a bead of the chain. -/
theorem main_mem {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {r : RawChain (Dec hWin 1)} (hr : r ∈ Sq γ α β) :
    ∃ l, r (mainIdx γ (fields r)) = some (l, mainBead γ r) := by
  have h : P287.lens2 γ (fields r) ∈ P287.sq2 α β := (P287.mem_square hα hαβ _).1 hr
  obtain ⟨-, h2, h3⟩ := P287.basic hα hαβ h
  obtain ⟨h4, -⟩ := P287.mainIdx_spec h2 h3
  have h5 : (r (mainIdx γ (fields r))).isSome := by
    unfold fields RawChain.map at h4 ⊢
    rwa [Option.isSome_map] at h4
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h5
  exact ⟨x.1, by rw [P287.main_eq r hx, hx]⟩

/-- **Rare beads in one cut disk.** -/
theorem rare_disk (hL : Q3_lengths) (hQ : Q3_limit) (hC : Q3_chain) (hCL : Q3_chain_limit) (h1 : Q1) (hm : Q1_match) (h4 : Q4_one) (ht : Q4_tail)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in lim2, NearBelow γ → ∀ (s : Side) (G : Bead γ → ℝ≥0∞), Measurable G →
      ∫⁻ p in SqD γ α β, ne1 (sumOf G (Cut.side γ s p)) ∂(beadLaw γ 2).prod (trunkLaw γ) ≤ δ + C * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ := by
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ δ / 2 := by
    obtain ⟨e, h5, h6⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos hδ.ne')
    exact ⟨e, ENNReal.ofReal_pos.1 h6.1, h6.2.le⟩
  obtain ⟨C, hC', ev⟩ := rare_chain hL hQ hC hCL h1 hm h4 ht hα hαβ (ENNReal.half_pos hδ.ne')
  refine ⟨C, hC', ?_⟩
  filter_upwards [ev, eventually_of _ (h4 α β hα hαβ e he)] with γ e1 e2 hγ s G hG
  have hn := below_near hγ
  obtain ⟨c, hW⟩ := exists_weld h1 hγ
  obtain ⟨M, -, hM⟩ := exists_NSet hL hn (p := fun _ => True) (fun _ _ _ => Iff.rfl) (ae_of_all _ fun _ => trivial)
  obtain ⟨A, mA, hA, aeA⟩ := exists_curves hn
  have mf : Measurable fun C : Chain (Bead γ) => ne1 (sumOf G C) := measurable_ne1.comp (S13V.meas_sumOf hG)
  have mF := measurable_readB (γ := γ) mA hA (sideOf s) mf
  have h5 := ((e2 hγ).2 _ mF fun x => by unfold readB; split_ifs; exacts [ne1_le _, zero_le]).2
  have := P287.trunk_prob hγ
  have a1 : ∫⁻ p in SqD γ α β, ne1 (sumOf G (Cut.side γ s p)) ∂(beadLaw γ 2).prod (trunkLaw γ) =
      ∫⁻ p in SqD γ α β, readB γ A (sideOf s) (fun C => ne1 (sumOf G C)) (p.1, fun _ => p.2) ∂(beadLaw γ 2).prod (trunkLaw γ) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    refine (Measure.quasiMeasurePreserving_snd.ae aeA).mono fun p hp => ?_
    exact (ite_eq_left hp).symm
  have a2 : ∫⁻ r in Sq γ α β, readB γ A (sideOf s) (fun C => ne1 (sumOf G C)) (mainBead γ r) ∂disksUpTo γ ≤
      ∫⁻ r in Sq γ α β, ne1 (sumOf G (sector γ (sideOf s) r)) ∂disksUpTo γ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Sq γ α β), ae_restrict_of_ae (ae_lens hW hL hC hm hγ hM)] with r h6 h7
    unfold readB
    split_ifs with h8
    swap
    · exact zero_le
    refine ne1_mono ?_
    obtain ⟨l, h9⟩ := main_mem hα hαβ h6
    rw [sum_sector _ h7.2.1 _ fun j l h c hj => by rw [const_one c]; exact goodWalls_of (outer_of (h7.1 j _ hj)).good _]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (mainIdx γ (fields r)))
    rw [h9]; rfl
  calc _ ≤ kap γ * ∫⁻ r in Sq γ α β, readB γ A (sideOf s) (fun C => ne1 (sumOf G C)) (mainBead γ r) ∂disksUpTo γ + ENNReal.ofReal e := by rw [a1]; exact h5
    _ ≤ (δ / 2 + C * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ) + δ / 2 := add_le_add ((mul_le_mul' le_rfl a2).trans (e1 hγ s G hG)) he'
    _ = _ := by rw [add_right_comm, ENNReal.add_halves]

end CriticalFK.P290
