import CriticalFK.P467Cells
import CriticalFK.P469LinkedLaw
import CriticalFK.P469GaugeNest
import CriticalFK.P469Exhaust

/-! P769, part 3: all nested lengths and the fields of all disks, as one function `Dt` of the pair; it does not see the ambient dilation,
and for almost every split it is a Borel function of the canonical representative. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P769
open S41 S44 P469
open P467 (nrm G0 Ad Cx cx TreeOK RR)

/-- The field of the disk with the address `j`. -/
def cf (j : Ad) (x : Duo) : Option HField := (cell j.1 x j.2).map fun v => v.duo.1
/-- All nested lengths, all disks. -/
def Dt (x : Duo) : (Side → S42.Nest) × (Ad → Option HField) := (fun s => nestLens s x, fun j => cf j x)

/-! ### Dilations -/

def fst' {α : Type} (f : ℕ → Option α) : Option α := if H : ∃ k, (f k).isSome then f (Nat.find H) else none

theorem fst'_map {α β : Type} (f : ℕ → Option α) (g : α → β) : (fst' f).map g = fst' fun k => (f k).map g := by
  unfold fst'
  by_cases H : ∃ k, (f k).isSome
  · have H' : ∃ k, ((f k).map g).isSome := by simpa using H
    rw [dite_eq_left H, dite_eq_left H']
    have e : Nat.find H = Nat.find H' := by
      refine le_antisymm (Nat.find_min' H ?_) (Nat.find_min' H' ?_)
      · simpa using Nat.find_spec H'
      · simpa using Nat.find_spec H
    rw [e]
  · have H' : ¬ ∃ k, ((f k).map g).isSome := by simpa using H
    rw [dite_eq_right H, dite_eq_right H']; rfl

theorem cell_eq (s : Side) (x : Duo) {σ : List ℕ} (hσ : σ ≠ []) :
    cell s x σ = (bead s x σ).bind fun v => fst' fun k => v.piece s s.opp (nodeLine s σ.length v.duo.2) k := by
  unfold cell; rw [ite_eq_right hσ]; rfl

theorem cell_data_eq {x y : Duo} {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (h : (bead s x σ).map nodeData = (bead s y σ).map nodeData) :
    (cell s x σ).map nodeData = (cell s y σ).map nodeData := by
  rw [cell_eq s x hσ, cell_eq s y hσ]
  cases hv : bead s x σ with
  | none =>
    cases hw : bead s y σ with
    | none => rfl
    | some w => rw [hv, hw] at h; exact absurd h (by simp)
  | some v =>
    cases hw : bead s y σ with
    | none => rw [hv, hw] at h; exact absurd h (by simp)
    | some w =>
      rw [hv, hw] at h
      have hd : v.duo = w.duo := congrArg Prod.snd (Option.some.inj h)
      show (fst' _).map _ = (fst' _).map _
      rw [fst'_map, fst'_map]
      congr 1
      funext k
      rw [hd]; exact piece_data_any hd _ _ _ k

theorem cf_nil (s : Side) (x : Duo) : cf (s, []) x = none := by simp [cf, cell]

theorem cf_eq {x y : Duo} (h : ∀ s σ, σ ≠ [] → (bead s x σ).map nodeData = (bead s y σ).map nodeData) (j : Ad) : cf j x = cf j y := by
  obtain ⟨s, σ⟩ := j
  by_cases hσ : σ = []
  · subst hσ; rw [cf_nil, cf_nil]
  · have := congrArg (Option.map fun p : ℝ × Duo => p.2.1) (cell_data_eq hσ (h s σ hσ))
    simp only [Option.map_map] at this
    exact this

theorem Dt_dil {x : Duo} {a : ℝ} (ha : 0 < a) (hg : ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) (hf : trunkLen .left x < ⊤)
    (hd : P282.Dil 2 x.1) (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) : Dt (dilDuo a x) = Dt x := by
  refine Prod.ext (funext fun s => nestLens_dil_of_good ha hg hf hd hl s) (funext fun j => ?_)
  exact cf_eq (fun s => bead_data_eq fun k => first_bead_data_dil ha (fun s => hg s [] ⟨0, x, id⟩ rfl) (initial_fields_dil hg hf) hl s k) j

section
variable {G : Set HField}

theorem ae_gauge_Dt (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair) (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hGa : ∀ᵐ h ∂D2, h ∈ G) : ∀ᵐ x ∂duoLaw, Dt (gaugeDuo G x) = Dt x := by
  filter_upwards [ae_good_representative hB hF h12 hGa] with x hx
  rw [gaugeDuo, ite_eq_left hx.1]
  exact Dt_dil (gaugeRadius_pos _) hx.2.1 hx.2.2.1 (hg _ hx.1).1 hx.2.2.2

theorem input_Dt_gauge (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair) (c : ℝ) (hG : MeasurableSet G)
    (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h) (hGa : ∀ᵐ h ∂D2, h ∈ G) (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) :
    ∀ᵐ z ∂splitBase, ∀ᵐ w ∂S07.signedInputLaw z c, Dt (duoOf c w) = Dt (gaugeDuo G (duoOf c w)) := by
  let P : Duo → Prop := fun y => ∃ x : Duo, gaugeDuo G x = y ∧ x.1 ∈ G ∧ (∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) ∧
    trunkLen .left x < ⊤ ∧ line (dilDuo (gaugeRadius x.1) x).2 = (line x.2).map (S16RB.mul ((gaugeRadius x.1 : ℂ)⁻¹))
  have hP : ∀ᵐ x ∂duoLaw, P (gaugeDuo G x) := (ae_good_representative hB hF h12 hGa).mono fun x hx => ⟨x, rfl, hx⟩
  filter_upwards [link_ae_gauge hL c hG hg hi hP, link_ae_first_mem hL c hG hGa hi, ae_input_line_gauge c] with z hp hm hl
  filter_upwards [hp, hm, hl] with w hw hwm hwl
  obtain ⟨x, he, hx, hgood, hf, hxl⟩ := hw
  have heq := gauge_eq_dil hx hwm he
  have hl := gauge_eq_line hx hwm he hxl hwl
  have ha : 0 < gaugeRadius x.1 * (gaugeRadius (duoOf c w).1)⁻¹ := mul_pos (gaugeRadius_pos x.1) (inv_pos.2 (gaugeRadius_pos _))
  have h1 := Dt_dil ha hgood hf (hg x.1 hx).1 ((congrArg (fun q : Duo => line q.2) heq).symm.trans hl)
  have h2 := Dt_dil (gaugeRadius_pos x.1) hgood hf (hg x.1 hx).1 hxl
  rw [← he, gaugeDuo, ite_eq_left hx, h2, ← h1]
  exact congrArg Dt heq

end

/-! ### Facts under `duoLaw` -/

theorem cf_mc {x : Duo} (h : TreeOK x) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) : cf (s, σ) x = (P467.mc s σ x).map fun v => v.2.1 := by
  rw [← P467.cell_mc h s hσ, Option.map_map]; rfl

theorem RR_cell {x : Duo} (h : TreeOK x) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) : RR (s, false, σ) x = (cell s x σ).map fun v => v.duo := by
  rw [RR, P467.mv0]
  simp only [Bool.false_eq_true, ite_false]
  rw [← P467.cell_mc h s hσ]
  simp only [Option.map_map]; rfl

theorem aem_Dt (c2 : CriticalFK.S41.C2) : AEMeasurable Dt duoLaw := by
  have ok : ∀ᵐ x ∂duoLaw, TreeOK x := P467.tree_ok P467.c1_holds c2
  let D' : Duo → (Side → S42.Nest) × (Ad → Option HField) := fun x =>
    (fun s => P467.ns (fun j => P467.lo j x) s, fun j => if j.2 = [] then none else (P467.mc j.1 j.2 x).map fun v => v.2.1)
  refine ⟨D', ?_, ok.mono fun x hx => Prod.ext (funext fun s => P467.nest_ns hx s) (funext fun j => ?_)⟩
  · refine Measurable.prodMk (measurable_pi_iff.2 fun s => (P467.measurable_ns s).comp (measurable_pi_iff.2 fun j => P467.measurable_lo j)) ?_
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j.2 = []
    · simp only [hj, ite_true]; exact measurable_const
    · simp only [hj, ite_false]
      exact (P467.measurable_omap measurable_snd.fst).comp (P467.measurable_mc _ _)
  · obtain ⟨s, σ⟩ := j
    show cf (s, σ) x = if σ = [] then none else _
    by_cases hσ : σ = []
    · subst hσ; rw [cf_nil, ite_eq_left rfl]
    · rw [ite_eq_right hσ, cf_mc hx hσ]

/-- The splits at which the canonical disk is good. -/
def Gs : Set (ℝ × ℝ) := {p | p ∈ F04.positiveQuadrant ∧ ∀ᵐ d ∂S05.J 2 (p.2, p.1), P281.markedVer 2 d ∈ G0}

theorem ae_Gs : ∀ᵐ p ∂P467.rho 2, p ∈ Gs := by
  have h : ∀ᵐ p ∂P467.rho 2, p ∈ F04.positiveQuadrant :=
    (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp => ⟨hp.1, hp.2⟩)
  exact h.and P467.marked_G

/-- What holds for the data of almost every pair. -/
structure Ok (D : (Side → S42.Nest) × (Ad → Option HField)) : Prop where
  can : ∀ j h, D.2 j = some h → nrm h = h ∧ h ∈ G0
  len : ∀ j h, D.2 j = some h → cellLens j.1 (D.1 j.1) j.2 ∈ Gs
  occ : ∀ j, j.2 ≠ [] → ((D.2 j).isSome ↔ (D.1 j.1 j.2).isSome)

theorem ae_Ok (hB : Q14_beads) (c2 : CriticalFK.S41.C2) : ∀ᵐ x ∂duoLaw, Ok (Dt x) := by
  have c1 := P467.c1_holds
  have ok : ∀ᵐ x ∂duoLaw, TreeOK x := P467.tree_ok c1 c2
  have act : ∀ j : Cx, P467.Act (j.1.2.length + 1) (cx j) := fun j => by
    simp only [P467.Act, cx, Bool.false_eq_true, ite_false]; exact ⟨j.2, Nat.lt_succ_self _⟩
  have h1 : ∀ᵐ x ∂duoLaw, ∀ j : Cx, ∀ y, RR (cx j) x = some y → sideLens 2 y.1 ∈ Gs := ae_all_iff.2 fun j => by
    have hW : P467.Wt (cx j) = 2 := by simp [P467.Wt, cx]
    exact (P467.levs c1 c2 (Nat.succ_ne_zero _)).av' (p := fun q => q ∈ Gs) (act j) (by rw [hW]; exact ae_Gs)
  have h2 : ∀ᵐ x ∂duoLaw, ∀ j : Cx, ∀ y, RR (cx j) x = some y → nrm y.1 = y.1 ∧ y.1 ∈ G0 := ae_all_iff.2 fun j => by
    refine (P467.levs c1 c2 (Nat.succ_ne_zero _)).transfer (act j) ?_
    have h3 : ∀ᵐ h ∂(beadLaw 2 (P467.Wt (cx j))).map nrm, nrm h = h ∧ h ∈ G0 := by
      refine (ae_map_iff P467.measurable_nrm.aemeasurable ((measurableSet_eq_fun P467.measurable_nrm measurable_id).inter P467.meas_G0)).2 ?_
      filter_upwards [P467.ae_G (P467.wt23 (cx j))] with h hh
      exact ⟨P467.nrm_of_md (P467.nrm_mem hh) (P467.md_nrm hh), P467.nrm_mem hh⟩
    exact Measure.quasiMeasurePreserving_fst.ae h3
  filter_upwards [ok, h1, h2, hB.1] with x hx h1 h2 h3
  have key : ∀ (j : Ad) (h : HField), cf j x = some h → ∃ hj : j.2 ≠ [], ∃ v : Node, cell j.1 x j.2 = some v ∧ v.duo.1 = h ∧
      RR (cx ⟨j, hj⟩) x = some v.duo := fun j h hh => by
    obtain ⟨s, σ⟩ := j
    by_cases hσ : σ = []
    · subst hσ; rw [cf_nil] at hh; exact absurd hh (by simp)
    · obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.1 hh
      refine ⟨hσ, v, hv, he, ?_⟩
      show RR (s, false, σ) x = _
      rw [RR_cell hx hσ, show cell s x σ = some v from hv]; rfl
  refine ⟨fun j h hh => ?_, fun j h hh => ?_, fun j hj => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · obtain ⟨hj, v, -, rfl, hy⟩ := key j h hh
    exact h2 _ _ hy
  · obtain ⟨hj, v, hv, rfl, hy⟩ := key j h hh
    show cellLens j.1 (nestLens j.1 x) j.2 ∈ Gs
    rw [P467.cell_lens hx hj hv]
    exact h1 _ _ hy
  · obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 hh
    obtain ⟨-, v, hv, -, -⟩ := key j h hh
    show (nestLens j.1 x j.2).isSome
    rw [cell_eq _ _ hj] at hv
    obtain ⟨u, hu, -⟩ := Option.bind_eq_some_iff.1 hv
    simp only [nestLens, hj, ite_false, hu, Option.map_some, Option.isSome_some]
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hh
    have := cell_some_of_goodNode hj hp (h3 j.1 j.2)
    show ((cell j.1 x j.2).map _).isSome
    rwa [Option.isSome_map]

/-- The same facts for the actual inputs, at almost every split. -/
theorem input_Ok (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair) (c2 : CriticalFK.S41.C2) (c : ℝ) :
    ∀ᵐ z ∂splitBase, ∀ᵐ w ∂S07.signedInputLaw z c, Ok (Dt (duoOf c w)) := by
  obtain ⟨G, hG, hg, hGa, hi⟩ := exists_gauge_set
  have h1 : ∀ᵐ x ∂duoLaw, Ok (Dt (gaugeDuo G x)) := by
    filter_upwards [ae_Ok hB c2, ae_gauge_Dt hB hF h12 hg hGa] with x h1 h2
    rwa [h2]
  filter_upwards [link_ae_gauge hL c hG hg hi (P := fun y => Ok (Dt y)) h1, input_Dt_gauge hL hB hF h12 c hG hg hGa hi] with z h1 h2
  filter_upwards [h1, h2] with w h1 h2
  rwa [h2]

end CriticalFK.P769
