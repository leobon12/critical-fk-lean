import CriticalFK.S44StatementsTexts

/-! The deterministic part of R_launch. Valid requests have exactly one solution,
including on exceptional fields. No cutting-law or regularity assumption is used. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

def Shaped (s : LaunchState) : Prop :=
  ∃ d, s.branch = S44.branchInField d s.constant s.auxiliary

theorem shaped_initial (d : S05.MarkedD) (c : ℝ) (J : Fld dWin) :
    Shaped (S44.initialLaunch d c J) := ⟨d, rfl⟩

theorem shaped_child (s : LaunchState) (ch : S05.PinchDisk S05.D) (u : ℝ) :
    Shaped (S44.childLaunch s ch u) := ⟨_, rfl⟩

theorem shaped_post (s : LaunchState) (ch : S05.Component S05.D) (u : ℝ) :
    Shaped (S44.postLaunch s ch u) := ⟨_, rfl⟩

/-- A surviving post exists by the extraction formula, for every input. -/
theorem remaining_exists {s : LaunchState} (hs : Shaped s) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (branchPath s.branch).1) :
    ∃ p, s.branch.exploration.remaining t = some p := by
  obtain ⟨d, hd⟩ := hs
  rw [hd] at ht ⊢
  change (t : ℝ≥0∞) < S05.duration 2 d
    (S44.signedExploration s.constant d.1.2 d.2 s.auxiliary).geometry at ht
  simp only [S44.branchInField, S44.signedSample, cutReadout,
    S05.pinchRun, S05.run, ht, ite_true]
  exact ⟨_, rfl⟩

/-- Total one-step evaluator; admissibility makes the two fallbacks irrelevant. -/
def step (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (F : LaunchFamily) (r : LaunchSite × ℝ) : LaunchState :=
  match r.1 with
  | .root => S44.initialLaunch (freshMarked d.1 r.2) c J
  | .same m => { S44.initialLaunch
      (freshMarked (F m).branch.parent.disk r.2) (F m).constant (F m).auxiliary
      with intoAncestor := (F m).intoAncestor }
  | .child m k => ((F m).branch.exploration.offspring k).elim
      (S44.initialLaunch d c J) (fun ch => S44.childLaunch (F m) ch r.2)
  | .post m t => ((F m).branch.exploration.remaining t).elim
      (S44.initialLaunch d c J) (fun p => S44.postLaunch (F m) p r.2)

def Earlier (n : ℕ) (r : LaunchSite × ℝ) : Prop :=
  match r.1 with
  | .root => True
  | .same m | .child m _ | .post m _ => m < n

def Ready (F : LaunchFamily) (r : LaunchSite × ℝ) : Prop :=
  match r.1 with
  | .root | .same _ => True
  | .child m k => ∃ ch, (F m).branch.exploration.offspring k = some ch
  | .post m t => ∃ p, (F m).branch.exploration.remaining t = some p

def Equation (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (F : LaunchFamily) (r : LaunchSite × ℝ) (s : LaunchState) : Prop :=
  match r.1 with
  | .root => s = S44.initialLaunch (freshMarked d.1 r.2) c J
  | .same m => s = { S44.initialLaunch
      (freshMarked (F m).branch.parent.disk r.2) (F m).constant (F m).auxiliary
      with intoAncestor := (F m).intoAncestor }
  | .child m k => ∃ ch, (F m).branch.exploration.offspring k = some ch ∧
      s = S44.childLaunch (F m) ch r.2
  | .post m t => ∃ p, (F m).branch.exploration.remaining t = some p ∧
      s = S44.postLaunch (F m) p r.2

theorem step_shaped (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (F : LaunchFamily) (r : LaunchSite × ℝ) : Shaped (step d c J F r) := by
  rcases r with ⟨r, u⟩
  cases r with
  | root => exact shaped_initial _ _ _
  | same m => exact ⟨_, rfl⟩
  | child m k =>
    simp only [step]
    cases (F m).branch.exploration.offspring k
    · exact shaped_initial _ _ _
    · exact shaped_child _ _ _
  | post m t =>
    simp only [step]
    cases (F m).branch.exploration.remaining t
    · exact shaped_initial _ _ _
    · exact shaped_post _ _ _

theorem step_equation (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (F : LaunchFamily) (r : LaunchSite × ℝ) (hr : Ready F r) :
    Equation d c J F r (step d c J F r) := by
  rcases r with ⟨r, u⟩
  cases r with
  | root => rfl
  | same m => rfl
  | child m k =>
    obtain ⟨ch, hch⟩ := hr
    exact ⟨ch, hch, by simp [step, hch]⟩
  | post m t =>
    obtain ⟨p, hp⟩ := hr
    exact ⟨p, hp, by simp [step, hp]⟩

theorem equation_eq_step {d : S05.MarkedD} {c : ℝ} {J : Fld dWin}
    {F : LaunchFamily} {r : LaunchSite × ℝ} {s : LaunchState}
    (h : Equation d c J F r s) : s = step d c J F r := by
  rcases r with ⟨r, u⟩
  cases r with
  | root => exact h
  | same m => exact h
  | child m k =>
    obtain ⟨ch, hch, hs⟩ := h
    simpa only [step, hch, Option.elim_some] using hs
  | post m t =>
    obtain ⟨p, hp, hs⟩ := h
    simpa only [step, hp, Option.elim_some] using hs

theorem history_eq {F G : LaunchFamily} {n : ℕ} (h : ∀ m < n, F m = G m) :
    abstractHistory F n = abstractHistory G n := by
  funext i
  simp only [abstractHistory, h i.val i.isLt]

theorem step_congr (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    {F G : LaunchFamily} {n : ℕ} {r : LaunchSite × ℝ}
    (h : ∀ m < n, F m = G m) (hr : Earlier n r) :
    step d c J F r = step d c J G r := by
  rcases r with ⟨r, u⟩
  cases r <;> simp_all [Earlier, step]

theorem equation_congr (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    {F G : LaunchFamily} {n : ℕ} {r : LaunchSite × ℝ} {s : LaunchState}
    (h : ∀ m < n, F m = G m) (hr : Earlier n r) :
    Equation d c J F r s ↔ Equation d c J G r s := by
  rcases r with ⟨r, u⟩
  cases r <;> simp_all [Earlier, Equation]

theorem admissible_earlier {R : LaunchProtocol} (hR : AdmissibleProtocol R)
    (n : ℕ) (F : LaunchFamily) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Earlier n (R n (abstractHistory F n) u) := by
  have h := (hR n).2 (abstractHistory F n) u hu.1 hu.2
  rcases h with ⟨_, _, h⟩
  unfold Earlier
  cases he : (R n (abstractHistory F n) u).1 <;> rw [he] at h
  · trivial
  · exact h
  · exact h.choose
  · exact h.choose

theorem admissible_ready {R : LaunchProtocol} (hR : AdmissibleProtocol R)
    (n : ℕ) (F : LaunchFamily) (hF : ∀ m < n, Shaped (F m))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Ready F (R n (abstractHistory F n) u) := by
  have h := (hR n).2 (abstractHistory F n) u hu.1 hu.2
  rcases h with ⟨_, _, h⟩
  unfold Ready
  cases he : (R n (abstractHistory F n) u).1 with
  | root => trivial
  | same m => trivial
  | child m k =>
    rw [he] at h
    obtain ⟨hm, hch⟩ := h
    have hsome : ((F m).branch.exploration.offspring k).isSome := by
      simpa [abstractHistory] using hch
    exact Option.isSome_iff_exists.mp hsome
  | post m t =>
    rw [he] at h
    obtain ⟨hm, ht⟩ := h
    exact remaining_exists (hF m hm) ht

/-- Explicit finite prefixes, extended by the initial state beyond their length. -/
def launchPrefix (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) : ℕ → LaunchFamily
  | 0 => fun _ => S44.initialLaunch d c J
  | n + 1 => let F := launchPrefix d c J U R n
      Function.update F n (step d c J F (R n (abstractHistory F n) (U n)))

def constructed (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) : LaunchFamily :=
  fun n => launchPrefix d c J U R (n + 1) n

theorem prefix_shaped (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) (n m : ℕ) :
    Shaped (launchPrefix d c J U R n m) := by
  induction n with
  | zero => exact shaped_initial _ _ _
  | succ n ih =>
    by_cases h : m = n
    · subst m
      simpa only [launchPrefix, Function.update_self] using step_shaped d c J
        (launchPrefix d c J U R n) (R n (abstractHistory (launchPrefix d c J U R n) n) (U n))
    · simpa only [launchPrefix, Function.update_of_ne h] using ih

theorem prefix_stable (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) {i n m : ℕ} (hi : i < n) (hn : n ≤ m) :
    launchPrefix d c J U R m i = launchPrefix d c J U R n i := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [launchPrefix, Function.update_of_ne (Nat.ne_of_lt (hi.trans_le hm)), ih]

theorem constructed_prefix (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) {n m : ℕ} (hm : m < n) :
    constructed d c J U R m = launchPrefix d c J U R n m :=
  (prefix_stable d c J U R (Nat.lt_succ_self m) hm).symm

theorem constructed_equations (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) (hR : AdmissibleProtocol R)
    (hU : ∀ n, U n ∈ Ioo (0 : ℝ) 1) :
    S44.LaunchEquations d c J U R (constructed d c J U R) := by
  intro n
  let F := launchPrefix d c J U R n
  have hF : ∀ m < n, constructed d c J U R m = F m :=
    fun m hm => constructed_prefix d c J U R hm
  have hh := history_eq hF
  change Equation d c J (constructed d c J U R)
    (R n (abstractHistory (constructed d c J U R) n) (U n))
    (constructed d c J U R n)
  rw [hh]
  rw [equation_congr d c J hF (admissible_earlier hR n F (hU n))]
  have hs : constructed d c J U R n = step d c J F
      (R n (abstractHistory F n) (U n)) := by
    simp only [constructed, launchPrefix, Function.update_self, F]
  rw [hs]
  exact step_equation d c J F _
    (admissible_ready hR n F (fun m _ => prefix_shaped d c J U R n m) (hU n))

theorem equations_unique {d : S05.MarkedD} {c : ℝ} {J : Fld dWin}
    {U : ℕ → ℝ} {R : LaunchProtocol} (hR : AdmissibleProtocol R)
    (hU : ∀ n, U n ∈ Ioo (0 : ℝ) 1) {F G : LaunchFamily}
    (hF : S44.LaunchEquations d c J U R F)
    (hG : S44.LaunchEquations d c J U R G) : F = G := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hf := equation_eq_step (hF n)
    have hg := equation_eq_step (hG n)
    rw [hf, hg, history_eq ih]
    exact step_congr d c J ih (admissible_earlier hR n G (hU n))

theorem launch_exists_unique (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) (hR : AdmissibleProtocol R)
    (hU : ∀ n, U n ∈ Ioo (0 : ℝ) 1) :
    ∃! F, S44.LaunchEquations d c J U R F :=
  ⟨constructed d c J U R, constructed_equations d c J U R hR hU,
    fun _ h => equations_unique hR hU h (constructed_equations d c J U R hR hU)⟩

theorem launchFamily_eq (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) (hR : AdmissibleProtocol R)
    (hU : ∀ n, U n ∈ Ioo (0 : ℝ) 1) :
    S44.launchFamily d c J U R = constructed d c J U R := by
  have he := (launch_exists_unique d c J U R hR hU).exists
  rw [S44.launchFamily, dite_eq_left he]
  exact equations_unique hR hU he.choose_spec (constructed_equations d c J U R hR hU)

theorem launchFamily_equations (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (U : ℕ → ℝ) (R : LaunchProtocol) (hR : AdmissibleProtocol R)
    (hU : ∀ n, U n ∈ Ioo (0 : ℝ) 1) :
    S44.LaunchEquations d c J U R (S44.launchFamily d c J U R) := by
  rw [launchFamily_eq d c J U R hR hU]
  exact constructed_equations d c J U R hR hU

instance freshUniforms_prob : IsProbabilityMeasure freshUniforms := by
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  unfold freshUniforms
  infer_instance

theorem ae_uniforms : ∀ᵐ U ∂freshUniforms, ∀ n, U n ∈ Ioo (0 : ℝ) 1 := by
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine ae_all_iff.2 fun n => ?_
  have h := (measurePreserving_eval_infinitePi
    (fun _ : ℕ => volume.restrict (Ioo (0 : ℝ) 1)) n).quasiMeasurePreserving
  exact h.ae (ae_restrict_mem measurableSet_Ioo)

/-- The equations clause of `R_launch` holds without any cutting-law input. -/
theorem ae_launchFamily_equations (z : ℝ × ℝ) (c : ℝ)
    (R : LaunchProtocol) (hR : AdmissibleProtocol R) :
    ∀ᵐ w ∂(signedInputLaw z c).prod freshUniforms,
      S44.LaunchEquations w.1.1 c w.1.2 w.2 R
        (S44.launchFamily w.1.1 c w.1.2 w.2 R) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_uniforms] with w hw
  exact launchFamily_equations w.1.1 c w.1.2 w.2 R hR hw

theorem ae_launchFamily_eq (z : ℝ × ℝ) (c : ℝ)
    (R : LaunchProtocol) (hR : AdmissibleProtocol R) :
    (fun w : (S05.MarkedD × Fld dWin) × (ℕ → ℝ) =>
      S44.launchFamily w.1.1 c w.1.2 w.2 R) =ᵐ[(signedInputLaw z c).prod freshUniforms]
    fun w => constructed w.1.1 c w.1.2 w.2 R := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_uniforms] with w hw
  exact launchFamily_eq w.1.1 c w.1.2 w.2 R hR hw

theorem aemeasurable_launchFamily_iff (z : ℝ × ℝ) (c : ℝ)
    (R : LaunchProtocol) (hR : AdmissibleProtocol R) :
    AEMeasurable (fun w : (S05.MarkedD × Fld dWin) × (ℕ → ℝ) =>
      S44.launchFamily w.1.1 c w.1.2 w.2 R) ((signedInputLaw z c).prod freshUniforms) ↔
    AEMeasurable (fun w : (S05.MarkedD × Fld dWin) × (ℕ → ℝ) =>
      constructed w.1.1 c w.1.2 w.2 R) ((signedInputLaw z c).prod freshUniforms) :=
  aemeasurable_congr (ae_launchFamily_eq z c R hR)

end CriticalFK.P474
