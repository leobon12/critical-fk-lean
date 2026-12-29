import CriticalFK.P2260Slot
import CriticalFK.P2250

/-! P2260, part 2 (one sample): a sequence v of labels on a side or on the rim of a caller g, at a place which avoids countably many levels (`Avoid`), is followed upwards. It ends in the inside of one side of one ring (`Found`), open to the roof of g; a caller above g saw it on one side
at one height which is no value of this side, or never (`Up`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2260
open I01 S08 P1153 P1374 P1644 P2179 P2250
open P143 (Val leftLim_zero)
open P1798 (sg src first_ev start_lim ev_lt state_ex state_next state_len)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt Goes)
open P1823 (Stop)
open P2220 (side_len stay)
open P2036 (nd)
open P2153 (roof)
open P865 (Under)
open P873 (child)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {v : ℕ → ℕ}

/-- The height, on the side k of the mother, of the place x of the rim of a negative child which was cut off at σ. -/
def lev (p q : S12.PrimaryNode) (k : Fin 2) (σ : ℝ≥0) (x : ℝ) : ℝ := if k = 0 then sideOf p k σ + perimOf q - x else sideOf p k σ + x

/-- The place on the rim, from its root and up to m turns, of the height h on the side k at time 0. -/
def place (p : S12.PrimaryNode) (k : Fin 2) (m : ℤ) (h : ℝ) : ℝ := if k = 0 then sourceOf p * perimOf p + (sideOf p k 0 - h) + m * perimOf p else sourceOf p * perimOf p - (sideOf p k 0 - h) + m * perimOf p

/-- **The places Fr of the rims are free**: on the way up they meet no value of a side and no root. -/
def Avoid (u : SurfaceInput) (Fr : S12.Address → ℝ → Prop) : Prop :=
  ∀ a i k σ X, BornAt u a i k σ → (nd u (kid a i)).2.1 = false → 0 < X → X < perimOf (nd u (kid a i)) → Fr (kid a i) X →
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf (nd u a) → ¬ Val (sideOf (nd u a) k) t (lev (nd u a) (nd u (kid a i)) k σ X)) ∧
    ∀ m : ℤ, place (nd u a) k m (lev (nd u a) (nd u (kid a i)) k σ X) ≠ 0 ∧ Fr a (place (nd u a) k m (lev (nd u a) (nd u (kid a i)) k σ X))

/-- The labels v lie inside of a side of a ring which is open to d. -/
def Found (y : RawSurfaceData Ω) (ω : Ω) (v : ℕ → ℕ) (d : S12.Address) : Prop :=
  ∃ r x n, Sides (surfaceInput y ω) r d ∧ 0 < x ∧ x < size (surfaceInput y ω) r d ∧ Goes y n x ∧ ∀ᶠ j in atTop, P2179.Ring y ω j r d (n j) (v j)

/-- What the callers above g saw of the labels v. -/
def Up (y : RawSurfaceData Ω) (ω : Ω) (v : ℕ → ℕ) (g : S12.Address) : Prop :=
  ∀ a i, Under (child a i) g → (roof (surfaceInput y ω) a = roof (surfaceInput y ω) g ∧ ∃ (k : Fin 2) (H : ℕ → ℕ) (h : ℝ), Goes y H h ∧ (∀ᶠ j in atTop, ∃ N, Sit (y.primary.finite j ω) a N (sg k) (H j) (v j)) ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a) → ¬ Val (sideOf (nd (surfaceInput y ω) a) k) t h) ∨ ∀ᶠ j in atTop, Nev (y.primary.finite j ω) a (v j)

/-- What is used of a sample. -/
structure Still (y : RawSurfaceData Ω) (ω : Ω) : Prop where
  calm : Calm y ω
  typ : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)

variable (S : Still y ω)
include S

theorem nice0 (g : S12.Address) : ∀ᶠ j in atTop, P2253.Nice (y.primary.finite j ω) 0 g := by
  obtain ⟨δ, d0, h⟩ := P2253.nice_ev S.calm.fit S.typ g
  filter_upwards [h, S.calm.fit.sam.fine.base.scale.eventually_gt_atTop 0] with j h1 h2
  exact h1 0 (by push_cast; positivity)

theorem way0 {b l : S12.Address} (hu : Under b l) : ∀ᶠ j in atTop, P2253.Way (y.primary.finite j ω) 0 b l := by
  obtain ⟨δ, d0, h⟩ := P2253.way_ev S.calm.fit S.typ hu
  filter_upwards [h, S.calm.fit.sam.fine.base.scale.eventually_gt_atTop 0] with j h1 h2
  exact h1 0 (by push_cast; positivity)

/-- New labels were never on a side above. -/
theorem up_new {g : S12.Address} {I : ℕ → ℕ} (h : ∀ᶠ j in atTop, ∃ z, requestState (y.primary.finite j ω) g (I j) = some z ∧ v j ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart, sideNumber d = v j) : Up y ω v g := by
  refine fun a i hu => .inr ?_
  filter_upwards [h, nice0 S a, nice0 S g, P2253.born_ev S.calm.fit a i, way0 S hu] with j ⟨z, h1, h2, h3⟩ h4 h5 h6 h7
  exact nev_new h4 h6 h7 h5 h1 h3 h2

/-- A number modulo the length of the rim. -/
theorem mod_lim {f per : ℕ → ℕ} {Y T : ℝ} (hf : Goes y f Y) (hp : Goes y per T) (h0 : 0 < Y) (h2 : Y < 2 * T) (hn : Y ≠ T) :
    ∃ m : ℤ, Goes y (fun j => f j % per j) (Y + m * T) ∧ 0 < Y + m * T ∧ Y + m * T < T := by
  have hP := S.calm.fit.sam.fine.base.scale
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨0, ?_, by push_cast; linarith, by push_cast; linarith⟩
    refine Tendsto.congr' ?_ (show Goes y f (Y + (0 : ℤ) * T) by simpa using hf)
    filter_upwards [ev_lt hP hf hp h] with j h1
    rw [Nat.mod_eq_of_lt (by exact_mod_cast h1)]
  · refine ⟨-1, ?_, by push_cast; linarith, by push_cast; linarith⟩
    have e : Y + ((-1 : ℤ) : ℝ) * T = Y - T := by push_cast; ring
    have h2p : Tendsto (fun j => ((2 * per j : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 (2 * T)) := (hp.const_mul 2).congr fun j => by push_cast; ring
    rw [e]
    refine Tendsto.congr' ?_ (hf.sub hp)
    filter_upwards [ev_lt hP hp hf h, ev_lt hP hf h2p h2] with j h1 h3
    have h1 : per j < f j := by exact_mod_cast h1
    have h3 : f j < 2 * per j := by exact_mod_cast h3
    have : f j % per j = f j - per j := by
      rw [Nat.mod_eq_sub_mod h1.le, Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.cast_sub h1.le, sub_div]

/-- **On a side.** -/
theorem side_up {g : S12.Address} {k : Fin 2} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) g)) {F H : ℕ → ℕ} {h : ℝ} (hF : Stop y.primary ω g (nd (surfaceInput y ω) g) 1 F s) (hH : Goes y H h)
    (hv : ∀ᶠ j in atTop, Sit (y.primary.finite j ω) g (F j) (sg k) (H j) (v j)) (h0 : 0 < h) (h1 : h < sideOf (nd (surfaceInput y ω) g) k s) (miss : ∀ r ≤ s, ¬ Val (sideOf (nd (surfaceInput y ω) g) k) r h)
    (hp : ∀ m : ℤ, place (nd (surfaceInput y ω) g) k m h ≠ 0)
    (hR : ∀ (m : ℤ) (n : ℕ → ℕ), (∀ᶠ j in atTop, RimAt y ω j g (n j) (v j)) → Goes y n (place (nd (surfaceInput y ω) g) k m h) → 0 < place (nd (surfaceInput y ω) g) k m h → place (nd (surfaceInput y ω) g) k m h < perimOf (nd (surfaceInput y ω) g) →
      Found y ω v (roof (surfaceInput y ω) g) ∧ Up y ω v g) : Found y ω v (roof (surfaceInput y ω) g) ∧ Up y ω v g := by
  have R := S.calm.ready
  have F' := R.facts
  have sf := S.calm.fit
  have b := sf.sam.fine.base
  have hP := b.scale
  have hw := F'.tree.node g
  have hG := S.calm.fine g
  set p := nd (surfaceInput y ω) g with hpd
  have pos : ∀ k, ∀ r ≤ s, 0 < sideOf p k r := fun k r hr => R.pos g k r (lt_of_le_of_lt (by exact_mod_cast hr) hs)
  have low' : ∀ σ : ℝ≥0, ∀ r, σ ≤ r → r ≤ s → sInf (P1676.lset (sideOf p k) (σ, true) (s, true)) ≤ sideOf p k r := fun σ r r1 r2 => by
    refine csInf_le ⟨0, ?_⟩ (.inl ⟨r, r1, r2, fun _ => rfl, rfl⟩)
    rintro x (⟨q, -, q2, -, rfl⟩ | ⟨q1, -⟩)
    · exact (pos k q q2).le
    · cases q1
  -- from an earlier step to F
  have back : ∀ {f : ℕ → ℕ}, (∀ᶠ j in atTop, f j ≤ F j) → (∀ᶠ j in atTop, ∀ i, f j ≤ i → i ≤ F j → H j < len y.primary ω g j i k) → ∀ᶠ j in atTop, Sit (y.primary.finite j ω) g (f j) (sg k) (H j) (v j) := fun {f} h1 h2 => by
    filter_upwards [h1, h2, hv] with j k1 k2 ⟨z, hz, k3⟩
    obtain ⟨z0, hz0⟩ := P2078.state_earlier k1 hz
    exact ⟨z0, hz0, (stay hz0 k1 hz fun q a1 a2 => k2 q a1 a2).symm.trans k3⟩
  rcases P2186.last_below (P2219.cad (surfaceInput y ω) g k) (t := (s, true)) (g := h) (fun h => by cases h) (by simp only [ite_true]; exact h1) miss with hl | ⟨σ, -, h4, -, h6, h7, h8⟩
  · -- there at time 0
    have stop0 := P2178.stop_zero sf g p
    have hD := holds b hw hG hs stop0 hF hl (fun r _ r2 => low' 0 r zero_le r2) hH
    have at0 := back (f := fun _ => 0) (.of_forall fun _ => Nat.zero_le _) hD
    obtain ⟨l0, pl, sl, sle⟩ := src_lim sf hw hG
    have m : ∀ k : Fin 2, Tendsto (fun j => (len y.primary ω g j 0 k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k 0)) := fun k => start_lim b hw hG l0 k
    have e : perimOf p = sideOf p 0 0 + sideOf p 1 0 := rfl
    have hh0 : h < sideOf p k 0 := hl.trans_le (low' 0 0 le_rfl zero_le)
    have p0 := pos 0 0 zero_le
    have p1 := pos 1 0 zero_le
    set A := sourceOf p * perimOf p with hA
    have A0 : 0 ≤ A := ge_of_tendsto sl ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
    have A1 : A ≤ perimOf p := le_of_tendsto_of_tendsto sl pl (by
      filter_upwards [sle, hP.eventually_gt_atTop 0] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.le) h2.le)
    have fe := first_ev sf.sam.typ hw
    set per : ℕ → ℕ := fun j => len y.primary ω g j 0 0 + len y.primary ω g j 0 1 + 2 with hper
    -- the number before the turn
    obtain ⟨f, Y, m₀, hf, eY, Y0, Y2, hn⟩ : ∃ (f : ℕ → ℕ) (Y : ℝ) (m₀ : ℤ), Goes y f Y ∧ Y = place p k m₀ h ∧ 0 < Y ∧ Y < 2 * perimOf p ∧ ∀ᶠ j in atTop, RimAt y ω j g (f j % per j) (v j) := by
      by_cases hk : k = 0
      · subst hk
        refine ⟨fun j => src y.primary ω g j + len y.primary ω g j 0 0 - H j, A + sideOf p 0 0 - h, 0, ?_, by simp only [place, ite_true]; push_cast; ring, by linarith, by linarith, ?_⟩
        · refine Tendsto.congr' ?_ ((sl.add (m 0)).sub hH)
          filter_upwards [hD] with j h1
          have := h1 0 le_rfl (Nat.zero_le _)
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        · filter_upwards [at0, fe, hD] with j ⟨z, hz, k1⟩ ⟨d, z0, c1, c2, c3, _, c4, c5⟩ k2
          cases hz.symm.trans c2
          rw [c4 _ (k2 0 le_rfl (Nat.zero_le _)), c3] at k1
          exact ⟨d, c1, k1⟩
      · obtain rfl : k = 1 := by omega
        refine ⟨fun j => src y.primary ω g j + len y.primary ω g j 0 0 + 2 + H j, A + sideOf p 0 0 + h, 1, ?_, by simp only [place, one_ne_zero, ite_false]; push_cast; linear_combination hA - e, by linarith, by linarith, ?_⟩
        · have h2 : Goes y (fun j => src y.primary ω g j + len y.primary ω g j 0 0) (A + sideOf p 0 0) := (sl.add (m 0)).congr fun j => by push_cast; ring
          exact ((P2217.add_lim hP 2 h2).add hH).congr fun j => by push_cast; ring
        · filter_upwards [at0, fe, hD] with j ⟨z, hz, k1⟩ ⟨d, z0, c1, c2, c3, _, c4, c5⟩ k2
          cases hz.symm.trans c2
          rw [c5 _ (k2 0 le_rfl (Nat.zero_le _)), c3] at k1
          exact ⟨d, c1, k1⟩
    have turn : ∀ m : ℤ, Y + m * perimOf p = place p k (m₀ + m) h := fun m => by
      rw [eY]; unfold place; split_ifs <;> push_cast <;> ring
    have ne : Y ≠ perimOf p := fun h => hp (m₀ + (-1 : ℤ)) (by rw [← turn, h]; push_cast; ring)
    obtain ⟨m₁, q1, q2, q3⟩ := mod_lim S hf pl Y0 Y2 ne
    rw [turn] at q1 q2 q3
    exact hR _ _ hn q1 q2 q3
  · -- created by a birth at σ
    have hσ : (σ : ℝ≥0∞) < lifeOf p := lt_of_le_of_lt (by exact_mod_cast h4) hs
    have hj : 0 < sideOf p k σ - Function.leftLim (sideOf p k) σ := by linarith
    obtain ⟨i, b1, b2, b3⟩ := P2219.birth R hσ hj.ne'
    rw [decide_eq_true hj] at b2
    rw [abs_of_pos hj] at b3
    obtain ⟨I, hI, hkid⟩ := P2078.kid_of sf b1
    have hG0 := (F'.jump_of b1).1
    have hle := after_le b hw h4 hs hG0 hI hF (k := k) (h6.trans h7).ne
    have stopI : Stop y.primary ω g p 1 (fun j => I j + 1) σ := ⟨(at_next hG0 hI).tendsto b hw, fun _ => ⟨I, hI, .of_forall fun _ => rfl⟩⟩
    have hD := holds b hw hG hs stopI hF h8 (fun r r1 r2 => low' σ r r1 r2) hH
    have at0 := back hle hD
    have tI := at_tendsto b hw hI
    have lB : Tendsto (fun j => (len y.primary ω g j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (Function.leftLim (sideOf p k) σ)) := lim_before b hw hσ hG0 hI le_rfl tI (.of_forall fun _ => le_rfl) k
    have lA : Tendsto (fun j => (len y.primary ω g j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k σ)) :=
      lim_after b hw hσ hG0 hI le_rfl ((at_next hG0 hI).tendsto b hw) (.of_forall fun _ => Nat.lt_succ_self _) k
    have hlt := ev_lt hP lB hH h6
    have hlt' := ev_lt hP hH lA h7
    obtain ⟨n1, n2, n3⟩ := kid_ne g i
    have hdk : ¬ (kid g i = [] ∨ roof (surfaceInput y ω) g = kid g i) := by
      rintro (h | h)
      · exact n1 h
      · have := (P2176.roof_prefix (v := surfaceInput y ω) (a := g)).length_le
        rw [h] at this; omega
    have hsz : size (surfaceInput y ω) (kid g i) (roof (surfaceInput y ω) g) = perimOf (nd (surfaceInput y ω) (kid g i)) := by unfold size; rw [ite_eq_right n1]
    have hsign : P1823.SignAt (surfaceInput y ω).1 (kid g i) := by
      unfold P1823.SignAt; rw [F'.tree.node (kid g i)]; exact b2
    -- one size
    have fin : ∀ᶠ j in atTop, P2179.Ring y ω j (kid g i) (roof (surfaceInput y ω) g) (len y.primary ω g j (I j + 1) k - H j) (v j) ∧
        ∃ z, requestState (y.primary.finite j ω) g (I j) = some z ∧ v j ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart, sideNumber d = v j := by
      filter_upwards [hkid, hlt, hlt', at0, nice0 S g] with j ⟨e, c, q1, q2, q3⟩ k1 k2 k3 k4
      have k1 : len y.primary ω g j (I j) k < H j := by exact_mod_cast k1
      have k2 : H j < len y.primary ω g j (I j + 1) k := by exact_mod_cast k2
      obtain ⟨z, hz⟩ := state_ex q1
      have hw' := state_next q1
      obtain ⟨hpe, -, -⟩ := request_fair hz q1
      have hst := hpe.2.2.2.1
      rw [state_len hz, state_len hw'] at hst
      obtain ⟨runs, hr⟩ := P2220.face_of (i := k) hst (show len y.primary ω g j (I j) k < len y.primary ω g j (I j + 1) k by omega)
      have hl := P2220.face_len hpe hr
      have e1 : (z.frame.sideList (sg k)).length = len y.primary ω g j (I j) k := side_len hz
      have e2 : (e.after.frame.sideList (sg k)).length = len y.primary ω g j (I j + 1) k := side_len hw'
      rw [e1, e2] at hl
      refine ⟨?_, z, hz, new_high k4 (Nat.le_succ _) k3 hz (by rw [e1]; exact k1.le)⟩
      obtain ⟨z', hz', k5⟩ := id k3
      cases hw'.symm.trans hz'
      unfold P2179.Ring
      rw [ite_eq_right hdk]
      refine ⟨g, i, rfl, c, e, I j, k, runs, q2, q1, by rw [P2066.kid_child]; exact q3, by rw [sg_name]; exact hr, by omega, by omega, e.after, hw', P2217.label_at _ _ (by omega) (by omega) ?_⟩
      rw [e2, show len y.primary ω g j (I j + 1) k - (len y.primary ω g j (I j + 1) k - H j) = H j by omega]
      exact k5
    refine ⟨⟨kid g i, sideOf p k σ - h, _, .inr ⟨n1, n2, hsign, .inr ⟨g, i, rfl, rfl⟩⟩, by linarith, by rw [hsz, b3]; linarith, ?_, fin.mono fun j h => h.1⟩, up_new S (fin.mono fun j h => h.2)⟩
    refine Tendsto.congr' ?_ (lA.sub hH)
    filter_upwards [hlt'] with j k2
    have k2 : H j < len y.primary ω g j (I j + 1) k := by exact_mod_cast k2
    rw [Nat.cast_sub k2.le, sub_div]

omit S in
/-- Lines of children end with a child. -/
theorem under_cases {a g : S12.Address} {i : ℕ} (h : Under (child a i) g) : ∃ a₀ i₀, g = child a₀ i₀ ∧ ((a = a₀ ∧ i = i₀) ∨ Under (child a i) a₀) := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, h1, s, h2⟩
  · exact ⟨a, i, h, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨c, s, h2, .inr h1⟩

/-- The jump of the side at a birth. -/
theorem jump_lim {a : S12.Address} {i : ℕ} {k : Fin 2} {σ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k σ) : (σ : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a) ∧ 0 < σ ∧ 0 < perimOf (nd (surfaceInput y ω) (kid a i)) ∧
    Tendsto (sideOf (nd (surfaceInput y ω) a) k) (𝓝[<] σ) (𝓝 (if (nd (surfaceInput y ω) (kid a i)).2.1 = true then sideOf (nd (surfaceInput y ω) a) k σ - perimOf (nd (surfaceInput y ω) (kid a i)) else sideOf (nd (surfaceInput y ω) a) k σ + perimOf (nd (surfaceInput y ω) (kid a i)))) := by
  have F := S.calm.ready.facts
  obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := hb
  cases Option.some.inj ((F.node_at a).symm.trans b1)
  cases Option.some.inj ((F.node_at _).symm.trans b2)
  refine ⟨b5, b4, b3, ?_⟩
  convert b6 using 2
  split_ifs <;> ring

/-- **The rim of a positive child** is new. -/
theorem up_face {a : S12.Address} {i : ℕ} (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = true) {n : ℕ → ℕ} (hn : ∀ᶠ j in atTop, RimAt y ω j (kid a i) (n j) (v j)) : Up y ω v (kid a i) := by
  obtain ⟨k, σ, hb⟩ := born_ex S.calm a i
  have F := S.calm.ready.facts
  have b := S.calm.fit.sam.fine.base
  have hw := F.tree.node a
  obtain ⟨hσ, h0, hq, hl⟩ := jump_lim S hb
  rw [ite_eq_left hs] at hl
  have nb := P143.leftNeBot h0
  have hL := leftLim_eq_of_tendsto hl
  have hG0 := (F.jump_of hb).1
  obtain ⟨I, hI, hkid⟩ := P2078.kid_of S.calm.fit hb
  have lB : Tendsto (fun j => (len y.primary ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 _) := lim_before b hw hσ hG0 hI le_rfl (at_tendsto b hw hI) (.of_forall fun _ => le_rfl) k
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 _) :=
    lim_after b hw hσ hG0 hI le_rfl ((at_next hG0 hI).tendsto b hw) (.of_forall fun _ => Nat.lt_succ_self _) k
  have hlt := ev_lt b.scale lB lA (by change Function.leftLim (sideOf (nd (surfaceInput y ω) a) k) σ < sideOf (nd (surfaceInput y ω) a) k σ; rw [hL]; linarith)
  have fin : ∀ᶠ j in atTop, Nev (y.primary.finite j ω) a (v j) ∧ ∃ z, requestState (y.primary.finite j ω) a (I j) = some z ∧ v j ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart, sideNumber d = v j := by
    filter_upwards [hkid, hlt, nice0 S a, hn] with j ⟨e, c, q1, q2, q3⟩ k1 k2 ⟨d, d1, d2⟩
    have k1 : len y.primary ω a j (I j) k < len y.primary ω a j (I j + 1) k := by exact_mod_cast k1
    obtain ⟨z, hz⟩ := state_ex q1
    have hst := (request_fair hz q1).1.2.2.2.1
    rw [state_len hz, state_len (state_next q1)] at hst
    obtain ⟨runs, hr⟩ := P2220.face_of (i := k) hst k1
    rw [P2066.kid_child] at d1
    cases q3.symm.trans d1
    rw [P505.detachedCaller_disk] at d2
    obtain ⟨h1, h2, h3⟩ := nev_face k2 q1 hr (List.mem_of_getElem? d2) hz
    exact ⟨h1, z, hz, h3, h2⟩
  intro a' i' hu
  obtain ⟨a₀, i₀, e, h⟩ := under_cases hu
  rw [P2066.kid_child] at e
  obtain ⟨rfl, rfl⟩ := P1649.kids_inj e
  rcases h with ⟨rfl, rfl⟩ | h
  · exact .inr (fin.mono fun j h => h.1)
  · refine .inr ?_
    have := up_new S (g := a) (fin.mono fun j h => h.2) a' i' h
    rcases this with ⟨-, k', H, h', -, h2, -⟩ | h2
    · exfalso
      obtain ⟨j, ⟨N, h3⟩, ⟨-, z, h4, h5, h6⟩, h7, h8, h9, h10⟩ := (h2.and (fin.and ((nice0 S a').and ((nice0 S a).and ((P2253.born_ev S.calm.fit a' i').and (way0 S h)))))).exists
      exact nev_new h7 h9 h10 h8 h4 h6 h5 _ _ _ h3
    · exact h2

/-- **On a rim.** -/
theorem rim_up {Fr : S12.Address → ℝ → Prop} (hA : Avoid (surfaceInput y ω) Fr) : ∀ (N : ℕ) (g : S12.Address), g.length = N → ∀ {n : ℕ → ℕ} {X : ℝ}, (∀ᶠ j in atTop, RimAt y ω j g (n j) (v j)) → Goes y n X → 0 < X →
    X < perimOf (nd (surfaceInput y ω) g) → Fr g X → Found y ω v (roof (surfaceInput y ω) g) ∧ Up y ω v g := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN n X hn hX X0 X1 hF
  have F := S.calm.ready.facts
  have b := S.calm.fit.sam.fine.base
  have hP := b.scale
  by_cases hc : g = [] ∨ P2176.Mark (surfaceInput y ω) g
  · -- the ring of g itself
    rw [roof_self hc]
    constructor
    · by_cases h : g = [] ∨ g = [0]
      · exact ⟨[], X, n, .inl ⟨rfl, h⟩, X0, by simpa [size] using X1, hX, hn.mono fun j h => by unfold P2179.Ring; rw [ite_eq_left (.inl rfl)]; exact h⟩
      · push Not at h
        exact ⟨g, X, n, .inr ⟨h.1, h.2, (hc.resolve_left h.1).resolve_left h.2, .inl rfl⟩, X0, by unfold size; rw [ite_eq_right h.1]; exact X1, hX, hn.mono fun j h => by unfold P2179.Ring; rw [ite_eq_left (.inr rfl)]; exact h⟩
    · intro a i hu
      obtain ⟨a₀, i₀, rfl, -⟩ := under_cases hu
      rw [← P2066.kid_child] at hc hn hu ⊢
      obtain ⟨n1, n2, -⟩ := kid_ne a₀ i₀
      have hs := (hc.resolve_left n1).resolve_left n2
      unfold P1823.SignAt at hs
      rw [F.tree.node (kid a₀ i₀)] at hs
      exact up_face S hs hn a i hu
  obtain ⟨a, i, rfl⟩ : ∃ a i, g = kid a i := by
    rcases address_cases g with h | h | h
    · exact absurd (.inl h) hc
    · exact absurd (.inr (.inl h)) hc
    · exact h
  have hs : ¬ P1823.SignAt (surfaceInput y ω).1 (kid a i) := fun h => hc (.inr (.inr h))
  have hs' : (nd (surfaceInput y ω) (kid a i)).2.1 = false := by
    unfold P1823.SignAt at hs; rw [F.tree.node (kid a i)] at hs
    exact Bool.not_eq_true _ ▸ hs
  obtain ⟨k, τ, hb⟩ := born_ex S.calm a i
  obtain ⟨A1, A2⟩ := hA a i k τ X hb hs' X0 X1 hF
  obtain ⟨hτ, τ0, hq, hl⟩ := jump_lim S hb
  rw [hs'] at hl
  simp only [Bool.false_eq_true, ite_false] at hl
  have hw := F.tree.node a
  have nb := P143.leftNeBot τ0
  have hL := leftLim_eq_of_tendsto hl
  have hG0 := (F.jump_of hb).1
  have pτ := S.calm.ready.pos a k τ hτ
  obtain ⟨I, hI, hkid⟩ := P2078.kid_of S.calm.fit hb
  set p := nd (surfaceInput y ω) a with hp
  set q := nd (surfaceInput y ω) (kid a i) with hqd
  set h := lev p q k τ X with hh
  have h0 : 0 < h := by rw [hh]; unfold lev; split_ifs <;> linarith
  have h1 : h < sideOf p k τ + perimOf q := by rw [hh]; unfold lev; split_ifs <;> linarith
  have tI := at_tendsto b hw hI
  have lB : Tendsto (fun j => (len y.primary ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k τ + perimOf q)) :=
    hL ▸ lim_before b hw hτ hG0 hI le_rfl tI (.of_forall fun _ => le_rfl) k
  have lA : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k τ)) :=
    lim_after b hw hτ hG0 hI le_rfl ((at_next hG0 hI).tendsto b hw) (.of_forall fun _ => Nat.lt_succ_self _) k
  -- the height before the birth
  set H : ℕ → ℕ := fun j => if k = 0 then len y.primary ω a j (I j) k - 1 - n j else len y.primary ω a j (I j + 1) k + 2 + n j with hHd
  have room : ∀ᶠ j in atTop, len y.primary ω a j (I j + 1) k + 2 + n j < len y.primary ω a j (I j) k := by
    have := ev_lt hP ((P2217.add_lim hP 2 lA).add hX |>.congr fun j => (add_div _ _ _).symm) lB (show sideOf p k τ + X < sideOf p k τ + perimOf q by linarith)
    filter_upwards [this] with j h; exact_mod_cast h
  have hH : Goes y H h := by
    by_cases hk : k = 0
    · have e : h = sideOf p k τ + perimOf q - X := by rw [hh]; unfold lev; rw [ite_eq_left hk]
      rw [e]
      refine Tendsto.congr' ?_ (lB.sub (P2217.add_lim hP 1 hX))
      filter_upwards [room] with j r
      simp only [hHd, ite_eq_left hk]
      rw [← sub_div, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    · have e : h = sideOf p k τ + X := by rw [hh]; unfold lev; rw [ite_eq_right hk]
      rw [e]
      refine ((P2217.add_lim hP 2 lA).add hX).congr fun j => ?_
      simp only [hHd, ite_eq_right hk]
      rw [← add_div]; push_cast; ring
  have atI : ∀ᶠ j in atTop, Sit (y.primary.finite j ω) a (I j) (sg k) (H j) (v j) := by
    filter_upwards [hkid, room, hn] with j ⟨e, c, q1, q2, q3⟩ k4 ⟨d, d1, d2⟩
    obtain ⟨z, hz⟩ := state_ex q1
    have hpe := (request_fair hz q1).1
    have hst := hpe.2.2.2.1
    rw [state_len hz, state_len (state_next q1)] at hst
    obtain ⟨r1, r2⟩ := P1798.bridge_of (i := k) hst (by change len y.primary ω a j (I j + 1) k + 1 < len y.primary ω a j (I j) k; omega)
    have r3 := P799.bridgeBoundaries_of _ _ z e hpe _ _ r1
    have e1 : (z.frame.sideList (sg k)).length = len y.primary ω a j (I j) k := side_len (i := k) hz
    rw [P2066.kid_child] at d1
    cases q3.symm.trans d1
    rw [P505.detachedCaller_disk, r3] at d2
    change (P799.bridgeList z.frame (sg k) (len y.primary ω a j (I j) k - len y.primary ω a j (I j + 1) k - 2))[n j]? = some (v j) at d2
    rw [P1798.child_place _ _ (by omega) (by omega), e1] at d2
    refine ⟨z, hz, ?_⟩
    rw [← d2]
    congr 1
    simp only [hHd]
    split_ifs <;> omega
  -- a time before the birth
  obtain ⟨D, D1, D2⟩ := exists_between h1
  obtain ⟨l, hlt, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' τ0).1 (hl.eventually_const_lt D2)
  obtain ⟨s, s1, s2⟩ := exists_between (show l < τ from hlt)
  have hsl : (s : ℝ≥0∞) < lifeOf p := lt_trans (ENNReal.coe_lt_coe.2 s2) hτ
  have high' : ∀ r, s ≤ r → r < τ → h < sideOf p k r := fun r r1 r2 => D1.trans (hsub ⟨s1.trans_le r1, r2⟩)
  obtain ⟨f, hf⟩ := stop_ex b hw hsl
  have low' := P2217.stays b hw (S.calm.fine a) s2 hτ hf hG0 hI (k := k) high' (by change h < Function.leftLim (sideOf p k) τ; rw [hL]; exact h1) hH
  have atF : ∀ᶠ j in atTop, Sit (y.primary.finite j ω) a (f j) (sg k) (H j) (v j) := by
    filter_upwards [atI, low', lt_ev b tendsto_id hf.1 tI (NNReal.coe_lt_coe.2 s2)] with j ⟨z, hz, k3⟩ k2 k5
    have k5 : f j ≤ I j := le_of_lt k5
    obtain ⟨z0, hz0⟩ := P2078.state_earlier k5 hz
    exact ⟨z0, hz0, (stay hz0 k5 hz fun r a1 a2 => k2 r a1 a2).symm.trans k3⟩
  obtain ⟨g1, g2⟩ := side_up S hsl hf hH atF h0 (high' s le_rfl s2) (fun r hr => A1 r (lt_of_le_of_lt (by exact_mod_cast hr) hsl)) (fun m => (A2 m).1) fun m n' k1 k2 k3 k4 =>
    ih _ (hN ▸ (kid_ne a i).2.2) a rfl k1 k2 k3 k4 (A2 m).2
  rw [roof_kid hs]
  refine ⟨g1, fun a' i' hu => ?_⟩
  rw [roof_kid hs]
  obtain ⟨a₀, i₀, e, h'⟩ := under_cases hu
  rw [P2066.kid_child] at e
  obtain ⟨rfl, rfl⟩ := P1649.kids_inj e
  rcases h' with ⟨rfl, rfl⟩ | h'
  · exact .inl ⟨rfl, k, H, h, hH, atI.mono fun j h => ⟨_, h⟩, A1⟩
  · exact g2 a' i' h'

end CriticalFK.P2260
#print axioms CriticalFK.P2260.rim_up
