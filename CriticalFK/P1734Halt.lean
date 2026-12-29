import CriticalFK.P1734Vol
import CriticalFK.P651Finite
import CriticalFK.P480Core

/-! P1734: the volume of a disk with a given profile at the root: a bridge at a given place, or a ring of degree 1. These are the disks at which
a route halts. A macroscopic critical piece stays free, so the volume takes a given value with probability at most C/n. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1734
open S03 P480 S48

theorem brJ_volume {D C E : S08.Filling} (h : BrJ D C E) : diskVolume D.2 = diskVolume C.2 + diskVolume E.2 := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h ⊢
  obtain ⟨e⟩ := (brJ_iff T C.2 E.2).mp h
  have hf := P73.cycleCount_equiv (nu T) _ e.e e.face
  rw [P73.cycleCount_rotation] at hf
  change Fintype.card (ST1.Face (ST1.representative T.2.val).1.val) = _ at hf
  change Fintype.card (ST1.Face (ST1.representative T.2.val).1.val) - 1 = _
  rw [hf]; exact P73.bridgeJoin_volume C.2 E.2

theorem fcJ_volume {D C E : S08.Filling} {word : List Bool} {k : ℕ} (h : FcJ D C E word) (hk : 0 < k) (hle : k ≤ E.1 + 1)
    {w : P73.BaseRing k C.1} (hw : Reads word w) : diskVolume D.2 = diskVolume E.2 + (diskVolume C.2 + k + C.1) := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h ⊢
  obtain ⟨e⟩ := (fcJ_iff T C.2 E.2 hk hle w word hw.1 hw.2).mp h
  have hf := P73.cycleCount_equiv (nu T) _ e.e e.face
  rw [P73.cycleCount_rotation] at hf
  change Fintype.card (ST1.Face (ST1.representative T.2.val).1.val) = _ at hf
  change Fintype.card (ST1.Face (ST1.representative T.2.val).1.val) - 1 = _
  rw [hf, P73.faceRing_volume E.2 C.2 k hk hle w.val]; ring

/-- A disk made of a first piece and of a free critical piece of length `q`. -/
theorem piece_bound (J : S08.Filling → S08.Filling → S08.Filling → Prop) (𝒞 : Set S08.Filling) (p q : ℕ) (κ : S08.Filling → ℝ≥0∞)
    (g : S08.Filling → ℕ) (ex : ∀ C ∈ 𝒞, ∀ E, E.1 = q → ∃ F, F.1 = p ∧ J F C E)
    (pcs : ∀ {F C E C' E'}, C ∈ 𝒞 → C' ∈ 𝒞 → E.1 = q → E'.1 = q → J F C E → J F C' E' → C = C' ∧ E = E')
    (src : ∀ {F F' C E}, C ∈ 𝒞 → E.1 = q → J F C E → J F' C E → F.1 = p → F'.1 = p → F = F')
    (wt : ∀ {F C E}, C ∈ 𝒞 → E.1 = q → F.1 = p → J F C E → fWeight F = κ C * fWeight E)
    (vol : ∀ {F C E}, C ∈ 𝒞 → E.1 = q → F.1 = p → J F C E → diskVolume F.2 = diskVolume E.2 + g C)
    (θ : ℝ≥0∞) (v : ℕ) (hθ : ∀ w ≤ v, crit q {E | diskVolume E.2 = w} ≤ θ) :
    crit p {F | (∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E) ∧ diskVolume F.2 = v} ≤ θ * crit p {F | ∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E} := by
  choose f f1 f2 using fun z : {C // C ∈ 𝒞} × {E : S08.Filling // E.1 = q} => ex z.1.1 z.1.2 z.2.1 z.2.2
  have finj : Function.Injective f := fun z z' h => by
    obtain ⟨h1, h2⟩ := pcs z.1.2 z'.1.2 z.2.2 z'.2.2 (f2 z) (h ▸ f2 z')
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  -- mass of a set of joined disks
  have mass : ∀ S : Set S08.Filling, crit p {F | (∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E) ∧ F ∈ S} =
      ∑' C : {C // C ∈ 𝒞}, κ C * diskPartition q X / diskPartition p X * crit q {E | ∃ h : E.1 = q, f (C, ⟨E, h⟩) ∈ S} := by
    intro S
    set T := {F | (∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E) ∧ F ∈ S}
    have h1 : crit p T = ∑' F, T.indicator (fun F => crit p {F}) F := (Measure.tsum_indicator_apply_singleton _ _ .of_discrete).symm
    have hsup : Function.support (T.indicator fun F => crit p {F}) ⊆ range f := by
      intro F hF
      have hT : F ∈ T := by by_contra hn; exact hF (indicator_of_notMem hn _)
      obtain ⟨⟨C, hC, E, hE, hJ⟩, -⟩ := hT
      have hp : F.1 = p := by
        by_contra hn
        refine hF ?_
        by_cases hT : F ∈ T
        · rw [indicator_of_mem hT]; exact crit_other hn
        · exact indicator_of_notMem hT _
      exact ⟨(⟨C, hC⟩, ⟨E, hE⟩), src hC hE (f2 (⟨C, hC⟩, ⟨E, hE⟩)) hJ (f1 _) hp⟩
    rw [h1, ← finj.tsum_eq hsup, ENNReal.tsum_prod']
    refine tsum_congr fun C => ?_
    set U := {E : S08.Filling | ∃ h : E.1 = q, f (C, ⟨E, h⟩) ∈ S}
    have h2 : crit q U = ∑' E, U.indicator (fun E => crit q {E}) E := (Measure.tsum_indicator_apply_singleton _ _ .of_discrete).symm
    have hs2 : Function.support (U.indicator fun E => crit q {E}) ⊆ {E | E.1 = q} := by
      intro E hE
      by_contra hn
      refine hE ?_
      by_cases hU : E ∈ U
      · rw [indicator_of_mem hU]; exact crit_other hn
      · exact indicator_of_notMem hU _
    rw [h2, ← tsum_subtype_eq_of_support_subset hs2, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun E => ?_
    have hE : E.1.1 = q := E.2
    have hm : f (C, E) ∈ T ↔ E.1 ∈ U :=
      ⟨fun h => ⟨hE, h.2⟩, fun h => ⟨⟨C, C.2, E, hE, f2 (C, E)⟩, h.2⟩⟩
    by_cases hU : E.1 ∈ U
    · rw [indicator_of_mem hU, indicator_of_mem (hm.2 hU), crit_atom (f1 _), crit_atom hE, wt C.2 hE (f1 _) (f2 (C, E))]
      have h3 := ENNReal.mul_inv_cancel (Z_ne_zero q) (Z_ne_top q)
      simp only [div_eq_mul_inv]
      calc _ = κ C * fWeight E * (diskPartition p X)⁻¹ * 1 := by ring
        _ = κ C * fWeight E * (diskPartition p X)⁻¹ * (diskPartition q X * (diskPartition q X)⁻¹) := by rw [h3]
        _ = _ := by ring
    · rw [indicator_of_notMem hU, indicator_of_notMem fun h => hU (hm.1 h), mul_zero]
  have e2 : {F : S08.Filling | ∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E} = {F | (∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E) ∧ F ∈ (univ : Set S08.Filling)} := by
    ext F; simp
  rw [e2, show {F : S08.Filling | (∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E) ∧ diskVolume F.2 = v} =
    {F | (∃ C ∈ 𝒞, ∃ E, E.1 = q ∧ J F C E) ∧ F ∈ {F : S08.Filling | diskVolume F.2 = v}} from rfl, mass, mass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun C => ?_
  have h1 : crit q {E | ∃ h : E.1 = q, f (C, ⟨E, h⟩) ∈ (univ : Set S08.Filling)} = 1 := by
    refine (prob_compl_eq_zero_iff (by exact .of_discrete)).1 (ae_iff.1 ?_)
    filter_upwards [crit_per q] with E hE using ⟨hE, trivial⟩
  have h2 : crit q {E | ∃ h : E.1 = q, f (C, ⟨E, h⟩) ∈ {F : S08.Filling | diskVolume F.2 = v}} ≤ θ := by
    by_cases hv : g C ≤ v
    · refine (measure_mono ?_).trans (hθ (v - g C) (Nat.sub_le _ _))
      rintro E ⟨hE, h⟩
      have h3 := vol C.2 hE (f1 _) (f2 (C, ⟨E, hE⟩))
      change diskVolume (f (C, ⟨E, hE⟩)).2 = v at h
      change diskVolume E.2 = _
      omega
    · refine (measure_mono (t := ∅) ?_).trans (by simp)
      rintro E ⟨hE, h⟩
      have h3 := vol C.2 hE (f1 _) (f2 (C, ⟨E, hE⟩))
      change diskVolume (f (C, ⟨E, hE⟩)).2 = v at h
      exact absurd h (by omega)
  rw [h1, mul_one, mul_comm θ]
  exact mul_le_mul_right h2 _

/-- The profile at the root: `some i`, a bridge with a first piece of length i; `none`, a ring of degree 1. -/
def Prof : Option ℕ → Set S08.Filling
  | some i => {F | ∃ C E, C.1 = i ∧ C.1 + E.1 + 2 = F.1 ∧ BrJ F C E}
  | none => {F | ∃ C E, E.1 + 1 = F.1 ∧ FcJ F C E (I01.runWord .left [C.1])}

theorem prof_bound (τ : Option ℕ) (p v : ℕ) (θ : ℝ≥0∞) (hp : 3 ≤ p)
    (h : ∀ q, p ≤ 2 * q + 2 → q ≤ p → ∀ w ≤ v, crit q {E | diskVolume E.2 = w} ≤ θ) :
    crit p {F | F ∈ Prof τ ∧ diskVolume F.2 = v} ≤ θ * crit p (Prof τ) := by
  have onp : ∀ S T : Set S08.Filling, (∀ F, F.1 = p → (F ∈ S ↔ F ∈ T)) → crit p S = crit p T := fun S T h => by
    refine measure_congr ?_
    filter_upwards [crit_per p] with F hF using propext (h F hF)
  cases τ with
  | none =>
    have key := piece_bound (fun F C E => FcJ F C E (I01.runWord .left [C.1])) univ p (p - 1)
      (fun C => 2 * ENNReal.ofReal X ^ (1 + C.1) * fWeight C) (fun C => diskVolume C.2 + 1 + C.1)
      (fun C _ E hE => by
        obtain ⟨w, hw⟩ := reads_runs .left [C.1] one_pos C.1 (by simp)
        obtain ⟨D, h1, h2⟩ := fcJ_exists (k := 1) C E one_pos (by omega) w hw
        exact ⟨D, by omega, h2⟩)
      (fun {F C E C' E'} _ _ hE hE' h h' => by
        obtain ⟨w, hw⟩ := reads_runs .left [C.1] one_pos C.1 (by simp)
        obtain ⟨w', hw'⟩ := reads_runs .left [C'.1] one_pos C'.1 (by simp)
        exact (h.pieces_unique h' (k := 1) (k' := 1) one_pos (by omega) hw one_pos (by omega) hw').2)
      (fun {F F' C E} _ hE h h' h1 h2 => by
        obtain ⟨w, hw⟩ := reads_runs .left [C.1] one_pos C.1 (by simp)
        exact h.source_unique h' (h1.trans h2.symm) (k := 1) one_pos (by omega) hw)
      (fun {F C E} _ hE hF h => by
        obtain ⟨w, hw⟩ := reads_runs .left [C.1] one_pos C.1 (by simp)
        rw [h.weight (k := 1) one_pos (by omega) hw, mul_assoc, mul_assoc, mul_assoc])
      (fun {F C E} _ hE hF h => by
        obtain ⟨w, hw⟩ := reads_runs .left [C.1] one_pos C.1 (by simp)
        exact fcJ_volume h (k := 1) one_pos (by omega) hw) θ v (h _ (by omega) (by omega))
    refine le_trans (le_of_eq (onp _ _ fun F hF => ?_)) (key.trans (le_of_eq (congrArg _ (onp _ _ fun F hF => ?_))))
    · exact and_congr_left fun _ => ⟨fun ⟨C, E, h1, h2⟩ => ⟨C, trivial, E, by omega, h2⟩, fun ⟨C, _, E, h1, h2⟩ => ⟨C, E, by omega, h2⟩⟩
    · exact ⟨fun ⟨C, _, E, h1, h2⟩ => ⟨C, E, by omega, h2⟩, fun ⟨C, E, h1, h2⟩ => ⟨C, trivial, E, by omega, h2⟩⟩
  | some i =>
    by_cases hi : i + 2 ≤ p
    swap
    · refine le_trans (le_of_eq ?_) (zero_le (a := _))
      rw [onp _ ∅ fun F hF => iff_of_false (by rintro ⟨⟨C, E, h1, h2, _⟩, _⟩; omega) (Set.notMem_empty F), measure_empty]
    rcases le_total (2 * i) (p - 2) with h2 | h2
    · have key := piece_bound (fun F C E => BrJ F C E) {C | C.1 = i} p (p - 2 - i) fWeight (fun C => diskVolume C.2)
        (fun C hC E hE => by
          have hC : C.1 = i := hC
          obtain ⟨D, h1, h2⟩ := brJ_exists C E
          exact ⟨D, by omega, h2⟩)
        (fun _ _ _ _ h h' => h.pieces_unique h') (fun _ _ h h' h1 h2 => h.source_unique h' (h1.trans h2.symm))
        (fun _ _ _ h => h.weight) (fun _ _ _ h => (brJ_volume h).trans (add_comm _ _)) θ v (h _ (by omega) (by omega))
      refine le_trans (le_of_eq (onp _ _ fun F hF => ?_)) (key.trans (le_of_eq (congrArg _ (onp _ _ fun F hF => ?_))))
      · exact and_congr_left fun _ => ⟨fun ⟨C, E, h1, h2, h3⟩ => ⟨C, h1, E, by omega, h3⟩,
          fun ⟨C, h1, E, h2, h3⟩ => ⟨C, E, h1, by have : C.1 = i := h1; omega, h3⟩⟩
      · exact ⟨fun ⟨C, h1, E, h2, h3⟩ => ⟨C, E, h1, by have : C.1 = i := h1; omega, h3⟩,
          fun ⟨C, E, h1, h2, h3⟩ => ⟨C, h1, E, by omega, h3⟩⟩
    · have key := piece_bound (fun F C E => BrJ F E C) {C | C.1 = p - 2 - i} p i fWeight (fun C => diskVolume C.2)
        (fun C hC E hE => by
          have hC : C.1 = p - 2 - i := hC
          obtain ⟨D, h1, h2⟩ := brJ_exists E C
          exact ⟨D, by omega, h2⟩)
        (fun _ _ _ _ h h' => (h.pieces_unique h').symm) (fun _ _ h h' h1 h2 => h.source_unique h' (h1.trans h2.symm))
        (fun _ _ _ h => h.weight.trans (mul_comm _ _)) (fun _ _ _ h => brJ_volume h) θ v (h _ (by omega) (by omega))
      refine le_trans (le_of_eq (onp _ _ fun F hF => ?_)) (key.trans (le_of_eq (congrArg _ (onp _ _ fun F hF => ?_))))
      · exact and_congr_left fun _ => ⟨fun ⟨C, E, h1, h2, h3⟩ => ⟨E, by change E.1 = _; omega, C, h1, h3⟩,
          fun ⟨C, h1, E, h2, h3⟩ => ⟨E, C, h2, by have : C.1 = p - 2 - i := h1; omega, h3⟩⟩
      · exact ⟨fun ⟨C, h1, E, h2, h3⟩ => ⟨E, C, h2, by have : C.1 = p - 2 - i := h1; omega, h3⟩,
          fun ⟨C, E, h1, h2, h3⟩ => ⟨E, by change E.1 = _; omega, C, h1, h3⟩⟩

/-- `F` rooted at its boundary slot `j`. -/
def rr (j : ℕ) (F : S08.Filling) : S08.Filling := ⟨F.1, (I01.reroot F.2 j).getD F.2⟩

theorem rr_volume (j : ℕ) (F : S08.Filling) : diskVolume (rr j F).2 = diskVolume F.2 := by
  obtain ⟨r, h⟩ := P651.reroot_spec F.2 j
  have hi := rer_iso h
  have hc := Fintype.card_congr r
  rcases hF : F with ⟨p, u | T⟩
  · subst hF
    have hp : p = 0 := u.2
    subst hp
    exact congrArg diskVolume ((P71.disk_zero _).trans (P71.disk_zero _).symm)
  · subst hF
    generalize hE : (I01.reroot (.inr T : Disk p) j).getD (.inr T) = E at *
    have e0 : rr j ⟨p, .inr T⟩ = ⟨p, E⟩ := by rw [rr, ← hE]
    rw [e0]
    rcases E with v | E
    · exact absurd v.2 T.2.property.1.ne'
    have h1 : 2 * (E.1 : ℕ) = 2 * (T.1 : ℕ) := by
      simpa [DiskDart, ST1.Dart, Nat.mul_comm] using hc
    have hv := P73.disk_volume_perimeter (.inr E : Disk p)
    have hv' := P73.disk_volume_perimeter (.inr T : Disk p)
    have he : P73.diskEdges (.inr E : Disk p) = E.1 := rfl
    have he' : P73.diskEdges (.inr T : Disk p) = T.1 := rfl
    dsimp only
    omega

theorem crit_rr (p j : ℕ) (S : Set S08.Filling) : crit p {F | rr j F ∈ S} = crit p S := by
  have h : (criticalDisk p).map (fun D => (I01.reroot D j).getD D) = criticalDisk p := P651.boltzmann_reroot p j X
  rw [crit, Measure.map_apply (measurable_of_countable _) .of_discrete, Measure.map_apply (measurable_of_countable _) .of_discrete]
  conv_rhs => rw [← h]
  rw [Measure.map_apply (measurable_of_countable _) .of_discrete]
  rfl

/-- **The volume of a disk with a given profile.** -/
theorem prof_volume {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : ∀ᶠ n : ℕ in atTop, ∀ (τ : Option ℕ) (p v j : ℕ), α ≤ p / B n → p / B n ≤ β → v ≤ 2 * n →
    crit p {F | rr j F ∈ Prof τ ∧ diskVolume F.2 = v} ≤ cst (α / 4) / n * crit p {F | rr j F ∈ Prof τ} := by
  filter_upwards [volume_bound (α := α / 4) (β := β) (by linarith) (by linarith), P70.B_tendsto.eventually_ge_atTop (4 / α),
    P70.B_tendsto.eventually_ge_atTop (3 / α), eventually_gt_atTop 0] with n hn hB hB3 hn0 τ p v j h1 h2 hv
  have hB0 : 0 < B n := lt_of_lt_of_le (by positivity) hB
  have h3 : α * B n ≤ p := (le_div_iff₀ hB0).1 h1
  have h4 : 4 ≤ α * B n := by rw [div_le_iff₀ hα] at hB; linarith
  have hp : 3 ≤ p := by
    have : (4 : ℝ) ≤ p := h4.trans h3
    have : 4 ≤ p := by exact_mod_cast this
    omega
  have key := prof_bound τ p v (cst (α / 4) / n) hp fun q hq hq' w hw => by
    rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hn0.ne')) (.inl (ENNReal.natCast_ne_top n)), mul_comm]
    refine hn q w ?_ ?_ (hw.trans hv)
    · rw [le_div_iff₀ hB0]
      have : (p : ℝ) ≤ 2 * q + 2 := by exact_mod_cast hq
      linarith
    · refine le_trans ?_ h2
      gcongr
  have e : {F : S08.Filling | rr j F ∈ Prof τ ∧ diskVolume F.2 = v} = {F | rr j F ∈ {F | F ∈ Prof τ ∧ diskVolume F.2 = v}} := by
    ext F; simp only [mem_ofPred_eq, rr_volume]
  rw [e, crit_rr, crit_rr p j (Prof τ)]
  exact key

end CriticalFK.P1734
