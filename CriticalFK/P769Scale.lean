import CriticalFK.P769Data
import CriticalFK.P769Root
import CriticalFK.P469PlanDefs
import CriticalFK.P469InputScale
import CriticalFK.P469Meas

/-! P769, part 6: `RootedCellLaw` passes to all multiples of a split. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P769
open S41 S44 P469 MoT.S13M
open P467 (nrm G0 Ad)

theorem fst'_uniq {α : Type} {f : ℕ → Option α} (h : ∃! k, (f k).isSome) {k : ℕ} (hk : (f k).isSome) : fst' f = f k := by
  have H : ∃ k, (f k).isSome := ⟨k, hk⟩
  unfold fst'
  rw [dite_eq_left H, h.unique (Nat.find_spec H) hk]

/-- The disks of the surface with a constant added. -/
theorem cf_shift {x : Duo} (h : ScaleReady x) (ho : Ok (Dt x)) (b : ℝ) (j : Ad) :
    cf j (shiftDuo b x) = (cf j x).map fun k => IGBlueprint.shift k b := by
  obtain ⟨s, σ⟩ := j
  by_cases hσ : σ = []
  · subst hσ; rw [cf_nil, cf_nil]; rfl
  have hb := h.bead_shift b s σ
  have hfit := fun k => ho.can (s, σ) k
  change ∀ k, cf (s, σ) x = some k → _ at hfit
  unfold cf at hfit ⊢
  simp only at hfit ⊢
  rw [cell_eq s _ hσ] at hfit ⊢
  rw [cell_eq s x hσ]
  cases hv : bead s x σ with
  | none =>
    rw [hv] at hb
    rw [Option.map_eq_none_iff.1 hb]; rfl
  | some v =>
    rw [hv] at hb hfit
    obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.1 hb
    have hd : w.duo = shiftDuo b v.duo := congrArg Prod.snd he
    have hg := h.good s σ hσ v hv
    have hn : σ.length ≠ 0 := by simpa using hσ
    have hf : ∀ k, ((nodeLists s σ.length v s).out k).isSome → P282.Dil 2 (fieldAt (nodeLists s σ.length v s).out k) := fun k hk => by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
      have h1 : (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := piece_some_iff.2 hk
      have h2 : (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).map (fun v => v.duo.1) = some p.2 := by
        have hp' : (cutList s s.opp v.duo (nodeLine s σ.length v.duo.2)).out k = some p := hp
        simp only [Node.piece, hp', Option.map_some]
      have h3 := hfit p.2 (by rw [Option.bind_some, fst'_uniq (hg.one hn) h1]; exact h2)
      rw [MoT.S13V.fieldAt_eq hp]
      exact P467.dil_of_nice (P467.fit h3.2).1
    have hch : Chords (Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2)) := by
      intro i l h curves hi
      obtain ⟨_, _, _, rfl⟩ := P291.raw_some hi
      exact ⟨hg.cut.1, hg.cut.2.1⟩
    rw [hw]
    show (fst' _).map _ = ((fst' _).map _).map _
    rw [fst'_map, fst'_map, fst'_map]
    congr 1
    funext k
    have hk := piece_data_shift (w := w) (curve := nodeLine s σ.length v.duo.2) hd ((nodeLists_spec hg hn).1 s) ((nodeLists_spec hg hn).2 s) hf hch k
    have hl : w.duo.2 = v.duo.2 := by rw [hd]; rfl
    rw [hl]
    have h5 := congrArg (Option.map fun p : ℝ × Duo => p.2.1) hk
    simp only [Option.map_map] at h5 ⊢
    exact h5

theorem cellLens_scale {a : ℝ} (ha : 0 < a) (s : Side) (N : S42.Nest) (σ : List ℕ) :
    cellLens s (scaleNest a N) σ = (a * (cellLens s N σ).1, a * (cellLens s N σ).2) := by
  have h1 : (((scaleNest a N) σ).map fun p => p.2.1).getD 0 = a * ((N σ).map fun p => p.2.1).getD 0 := by
    unfold scaleNest; cases N σ <;> simp
  have h2 : (S42.outer ((scaleNest a N).row σ)).toReal = a * (S42.outer (N.row σ)).toReal := by
    rw [scaleNest_row, scaleRow_outer ha.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  unfold cellLens
  simp only [h1, h2]
  cases s <;> rfl

theorem measurable_scaleNest' (a : ℝ) : Measurable (scaleNest a) := by
  refine measurable_pi_iff.2 fun σ => ?_
  have h : Measurable fun p : ℝ × (ℝ × ℝ) => (a * p.1, (a * p.2.1, a * p.2.2)) := by fun_prop
  exact (P467.measurable_omap h).comp (measurable_pi_apply _)

theorem elim_cell {j : Ad} {x : Duo} {a : ℝ≥0∞} (F : HField → ℝ≥0∞) : (cell j.1 x j.2).elim a (fun v => F v.duo.1) = (cf j x).elim a F := by
  unfold cf; cases cell j.1 x j.2 <;> rfl

theorem elim_cell' {j : Ad} {x : Duo} {a b : ℝ≥0∞} : (cell j.1 x j.2).elim a (fun _ => b) = (cf j x).elim a fun _ => b := elim_cell fun _ => b

section
variable {x : Duo} {l : ℝ} {f : S05.D → ℝ≥0∞} {j : Ad}

/-- One factor on the left. -/
theorem factor_left (h1 : ScaleReady x) (h2 : Ok (Dt x)) (e : Bool) :
    (cell j.1 (shiftDuo (Real.log l) x) j.2).elim 1 (fun v => f (rootedDisk v.duo.1 e)) =
      (cell j.1 x j.2).elim 1 fun v => f (P230.resc (Real.log l) (rootedDisk v.duo.1 e).1, (rootedDisk v.duo.1 e).2) := by
  refine (elim_cell (j := j) fun k => f (rootedDisk k e)).trans ?_
  refine Eq.trans ?_ (elim_cell (j := j) fun k => f (P230.resc (Real.log l) (rootedDisk k e).1, (rootedDisk k e).2)).symm
  rw [cf_shift h1 h2]
  generalize cf j x = o
  cases o with
  | none => rfl
  | some k => exact congrArg f (rooted_shift k _ _)

theorem opt_right (hl : 0 < l) (mf : Measurable f) (b : ℝ) (o : Option HField) {p : ℝ × ℝ} (hp : ∀ k, o = some k → 0 < p.1 + p.2) :
    (o.map fun k => IGBlueprint.shift k b).elim 1 (fun _ => ∫⁻ d, f d ∂S05.K 2 (l * (p.1 + p.2))) =
      o.elim 1 fun _ => ∫⁻ d, f (P230.resc (Real.log l) d.1, d.2) ∂S05.K 2 (p.1 + p.2) := by
  cases o with
  | none => rw [Option.map_none, Option.elim_none, Option.elim_none]
  | some k =>
    rw [Option.map_some, Option.elim_some, Option.elim_some]
    exact (resc_K hl (hp k rfl) mf).symm

theorem len_pos (h2 : Ok (Dt x)) (k : HField) (hk : cf j x = some k) :
    0 < (cellLens j.1 (nestLens j.1 x) j.2).1 + (cellLens j.1 (nestLens j.1 x) j.2).2 := by
  have h := (h2.len j k hk).1
  exact add_pos h.1 h.2

/-- One factor on the right. -/
theorem factor_right (hl : 0 < l) (h1 : ScaleReady x) (h2 : Ok (Dt x)) (mf : Measurable f) :
    (cell j.1 (shiftDuo (Real.log l) x) j.2).elim 1 (fun _ => ∫⁻ d, f d ∂S05.K 2
        ((cellLens j.1 (scaleNest l (nestLens j.1 x)) j.2).1 + (cellLens j.1 (scaleNest l (nestLens j.1 x)) j.2).2)) =
      (cell j.1 x j.2).elim 1 fun _ => ∫⁻ d, f (P230.resc (Real.log l) d.1, d.2) ∂S05.K 2
        ((cellLens j.1 (nestLens j.1 x) j.2).1 + (cellLens j.1 (nestLens j.1 x) j.2).2) := by
  have e : (cellLens j.1 (scaleNest l (nestLens j.1 x)) j.2).1 + (cellLens j.1 (scaleNest l (nestLens j.1 x)) j.2).2 =
      l * ((cellLens j.1 (nestLens j.1 x) j.2).1 + (cellLens j.1 (nestLens j.1 x) j.2).2) := by
    rw [cellLens_scale hl, mul_add]
  rw [e, elim_cell', elim_cell', cf_shift h1 h2]
  exact opt_right hl mf _ _ (len_pos h2)

end

/-- **All perimeters.** -/
theorem law_scale (hS : Q14_scale) (c : ℝ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    (hr : ∀ᵐ w ∂S07.signedInputLaw z c, ScaleReady (duoOf c w)) (ho : ∀ᵐ w ∂S07.signedInputLaw z c, Ok (Dt (duoOf c w)))
    (h : RootedCellLaw c z) {l : ℝ} (hl : 0 < l) : RootedCellLaw c (l * z.1, l * z.2) := by
  intro n addr hinj hne f mf hf hf1 G mG
  let e : DiskInput ≃ᵐ DiskInput :=
    ⟨⟨scaleInput l, scaleInput l⁻¹, scale_inv, fun w => by simpa using scale_inv (l := l⁻¹) w⟩, measurable_scaleInput l, measurable_scaleInput l⁻¹⟩
  have hex : Real.exp (Real.log l) = l := Real.exp_log hl
  have mr : Measurable fun d : S05.D => (P230.resc (Real.log l) d.1, d.2) := (P230.measurable_resc _).prodMap measurable_id
  have H := h n addr hinj hne (fun i d => f i (P230.resc (Real.log l) d.1, d.2)) (fun i => (mf i).comp mr) (fun i => resc_inv _ (hf i))
    (fun i d => hf1 i _) (fun N => G fun s => scaleNest l (N s))
    (mG.comp (measurable_pi_iff.2 fun s => (measurable_scaleNest' l).comp (measurable_pi_apply s)))
  have hn : ∀ x, ScaleReady x → (fun s => nestLens s (shiftDuo (Real.log l) x)) = fun s => scaleNest l (nestLens s x) := fun x hx =>
    funext fun s => by rw [hx.nests_shift, hex]
  rw [← (hS l hl z hz c).1]
  refine (lintegral_map_equiv _ e).trans (Eq.trans ?_ (lintegral_map_equiv _ e).symm)
  refine Eq.trans (lintegral_congr_ae ?_) (H.trans (lintegral_congr_ae ?_))
  · filter_upwards [hr, ho, (hS l hl z hz c).2] with w h1 h2 h3
    have h3 : duoOf c (e w) = shiftDuo (Real.log l) (duoOf c w) := h3
    rw [h3, hn _ h1]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => factor_left h1 h2 _)
  · filter_upwards [hr, ho, (hS l hl z hz c).2] with w h1 h2 h3
    have h3 : duoOf c (e w) = shiftDuo (Real.log l) (duoOf c w) := h3
    have h5 : ∀ s, nestLens s (shiftDuo (Real.log l) (duoOf c w)) = scaleNest l (nestLens s (duoOf c w)) := congrFun (hn _ h1)
    simp only [h3, h5]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (factor_right hl h1 h2 (mf i)).symm)

end CriticalFK.P769
