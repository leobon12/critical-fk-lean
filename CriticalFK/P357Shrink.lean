import CriticalFK.P357Nest
import CriticalFK.P220Large

/-! The means of the nested layers depend on the walls only, and the cells shrink. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P357
open S10 P202 P209

section two
variable {J J' : AuxiliaryField} (hJ : Nice J) (hJ' : Nice J') {p : Bool} (hM : More p J) (hM' : More p J')
  (he : walls p J = walls p J') {P : Wall} (hP : Occurs (walls p J) P) {t : Side} (hs : pole ∉ P.side t)
include hJ hJ' hM hM' he hP hs

theorem gap_same {n : ℕ} : ∀ {V : Wall} {u : Side}, Desc (walls p J) P t n V u →
    P209.gap J P V = P209.gap J' P V := by
  have key : ∀ {W : Wall} (_ : Occurs (walls p J) W) {s : Side} (_ : pole ∉ W.side s) {V : Wall} {u : Side},
      Edge (walls p J) W s V u → P209.gap J W V = P209.gap J' W V := fun {W} hW {s} hsW {V} {u} hV => by
    rw [sign_rule hJ hM hW hsW hV, sign_rule hJ' hM' (he ▸ hW) hsW (he ▸ hV)]
  induction n with
  | zero => intro V u h; exact key hP hs h
  | succ n ih =>
    rintro Y w ⟨V, u, hV, hY⟩
    rw [gap_add J P V Y, gap_add J' P V Y, ih hV, key (desc_occ hV) (fun h => hs (desc_sub hV h)) hY]

/-- **The means are the same.** -/
theorem mean_same (n : ℕ) (z : ℂ) :
    layerMean (sideWindow P t) (nl J P t n) z = layerMean (sideWindow P t) (nl J' P t n) z := by
  have h1 := known hJ hM hP (t := t) n
  have h2 := known hJ' hM' (he ▸ hP) (t := t) n
  by_cases h : z ∈ P201.off (sideWindow P t) (nl J P t n)
  · obtain ⟨V, u, hV, hz⟩ := (h1.mem z).1 h
    rw [h1.mean V u hV z hz, h2.mean V u (he ▸ hV) z hz, gap_same hJ hJ' hM hM' he hP hs hV]
  · have h' : z ∉ P201.off (sideWindow P t) (nl J' P t n) := fun h3 => h ((h1.mem z).2 (by
      have := (h2.mem z).1 h3; rwa [← he] at this))
    rw [P201.layerMean_eq, P201.layerMean_eq, ite_eq_right h, ite_eq_right h']
end two

section one
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {P : Wall} (hP : Occurs S P) {t : Side}

/-- The names of the walls between. -/
def Btw (S : WallSystem) (P : Wall) (t : Side) (V : Wall) (u : Side) : Set ℕ :=
  {n | ∃ X, S n = some X ∧ ∃ v, V.side u ⊆ X.side v ∧ X.side v ⊆ P.side t ∧ X.loop ≠ P.loop}

theorem desc_ne (hS : ValidSystem p S) (hP : Occurs S P) {n : ℕ} {V : Wall} {u : Side} (h : Desc S P t n V u) :
    V.loop ≠ P.loop := fun e => by
  have hPv := valid_of hS hP
  have h1 : V.loop.trace ⊆ P.side t := by
    cases n with
    | zero => exact inn_trace hS hP h.1
    | succ n => obtain ⟨X, v, hX, h⟩ := h; exact (inn_trace hS (desc_occ hX) h.1).trans (desc_sub hX)
  obtain ⟨x, hx⟩ := (trace_connected (valid_of hS (desc_occ h))).nonempty
  exact (side_disj hPv t).le_bot ⟨h1 hx, e ▸ hx⟩

include hS hP

theorem btw_card {n : ℕ} : ∀ {V : Wall} {u : Side}, Desc S P t n V u → ((n + 1 : ℕ) : ℕ∞) ≤ (Btw S P t V u).encard := by
  induction n with
  | zero =>
    intro V u h
    obtain ⟨m, hm⟩ := desc_occ h
    have : (Btw S P t V u).Nonempty := ⟨m, V, hm, u, Subset.rfl, desc_sub h, desc_ne hS hP h⟩
    simpa using one_le_encard_iff_nonempty.2 this
  | succ n ih =>
    rintro Y w ⟨V, u, hV, hY⟩
    have hd : Desc S P t (n + 1) Y w := ⟨V, u, hV, hY⟩
    obtain ⟨m, hm⟩ := desc_occ hd
    have hYv := valid_of hS (desc_occ hd)
    have h1 : m ∉ Btw S P t V u := by
      rintro ⟨X, hX, v, h1, -, -⟩
      obtain rfl : Y = X := Option.some.inj (hm.symm.trans hX)
      obtain ⟨x, hx⟩ := (trace_connected hYv).nonempty
      exact (side_disj hYv v).le_bot ⟨h1 (inn_trace hS (desc_occ hV) hY.1 hx), hx⟩
    have h2 : insert m (Btw S P t V u) ⊆ Btw S P t Y w := by
      rintro k (rfl | ⟨X, hX, v, h1, h2, h3⟩)
      · exact ⟨Y, hm, w, Subset.rfl, desc_sub hd, desc_ne hS hP hd⟩
      · exact ⟨X, hX, v, hY.1.2.2.trans h1, h2, h3⟩
    calc ((n + 1 + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (Btw S P t V u).encard + 1 := by gcongr; exact ih hV
      _ = (insert m (Btw S P t V u)).encard := (encard_insert_of_notMem h1).symm
      _ ≤ _ := encard_le_encard h2

/-- The descendants of late generations are small. -/
theorem desc_small (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace) (hs : pole ∉ P.side t) {r : ℝ} (hr : 0 < r) :
    ∃ N, ∀ n ≥ N, ∀ V u, Desc S P t n V u → ∃ a, (sideWindow V u : Set ℂ) ⊆ ball a r := by
  have hPv := valid_of hS hP
  have hK := P220.disk_compact hPv (hp P hP) hs
  have hF := P220.large_finite hS hp hK hr
  refine ⟨hF.toFinset.card, fun n hn V u hV => ?_⟩
  have hVo := desc_occ hV
  have hVv := valid_of hS hVo
  have hsV : pole ∉ V.side u := fun h => hs (desc_sub hV h)
  have hdV : P220.disk V u ⊆ P220.disk P t := P220.disk_mono hPv hVv (desc_sub hV)
  have hsmall : diam (P220.disk V u) < r := by
    by_contra hcon
    push Not at hcon
    have h1 : Btw S P t V u ⊆ hF.toFinset := by
      rintro m ⟨X, hX, v, h1, h2, h3⟩
      have hXv := valid_of hS ⟨m, hX⟩
      have hsX : pole ∉ X.side v := fun h => hs (h2 h)
      rw [Finite.coe_toFinset]
      have hc := P220.disk_compact hXv (hp X ⟨m, hX⟩) hsX
      exact ⟨X, v, hX, hsX, P220.disk_mono hPv hXv h2,
        hcon.trans (diam_mono (P220.disk_mono hXv hVv h1) hc.isBounded)⟩
    have h2 := (btw_card hS hP hV).trans (encard_le_encard h1)
    rw [encard_coe_eq_coe_finsetCard] at h2
    have h3 : n + 1 ≤ hF.toFinset.card := by exact_mod_cast h2
    omega
  have hcV := P220.disk_compact hVv (hp V hVo) hsV
  have hin : (sideWindow V u : Set ℂ) ⊆ P220.disk V u := fun z hz => by
    have : z ∈ points (sideWindow V u) := hz
    rw [points_sideWindow hVv] at this
    exact Or.inl this
  obtain ⟨a, ha⟩ := sideWindow_nonempty hVv u
  exact ⟨a, fun z hz => mem_ball.2 ((dist_le_diam_of_mem hcV.isBounded (hin hz) (hin ha)).trans_lt hsmall)⟩
end one

/-- **The variance left goes to zero.** -/
theorem var_zero {J : AuxiliaryField} (hJ : Nice J) {p : Bool} (hM : More p J) {P : Wall} (hP : Occurs (walls p J) P)
    {t : Side} (hs : pole ∉ P.side t) (φ : Test (sideWindow P t)) :
    Tendsto (fun n => P201.gv (P201.off (sideWindow P t) (nl J P t n) : Set ℂ) φ) atTop (𝓝 0) := by
  have hPv := valid_of (hJ.valid p) hP
  have hU := (P220.disk_jordan hPv (hJ.noPole p P hP) hs).2
  have e : ∀ n, nl J P t n = lv (sideWindow P t) (P.datum t) n (restrictField (sideWindow P t) (liftAtWall J P)) := fun _ => rfl
  simp only [e]
  refine shr_gv hU (fun r hr => ?_) φ
  obtain ⟨N, hN⟩ := desc_small (hJ.valid p) hP (hJ.noPole p) hs hr
  refine ⟨N, fun n hn k hk => ?_⟩
  rw [← e] at hk ⊢
  have hKn := known hJ hM hP (t := t) n
  obtain ⟨V, u, hV, hz⟩ := (hKn.mem _).1 hk.1
  have h1 := hKn.cel V u hV _ hz
  rw [P201.ix_rat hk] at h1
  rw [h1]; exact hN n hn V u hV

end CriticalFK.P357
