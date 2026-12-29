import CriticalFK.P1552Trans
import CriticalFK.H24Split

/-! P1552: two routes with the same past in O run together inside P: the change of time is a shift (`together`), and one address of the second tour follows
the whole arc if one address of the first does (`stays`). No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01
open K13 (Data)

theorem before_iff {D : Data} {n j : ℕ} (hi : InjOn (track D n j) {u | (u : ℝ≥0∞) < life D n j}) {u u' : ℝ≥0}
    (h : (u : ℝ≥0∞) < life D n j) (h' : (u' : ℝ≥0∞) < life D n j) : Before D n j (track D n j u) (track D n j u') ↔ u ≤ u' := by
  refine ⟨?_,fun hu => ⟨u,u',hu,h',rfl,rfl⟩⟩
  rintro ⟨x,y,hxy,hy,e,e'⟩
  have hx : (x : ℝ≥0∞) < life D n j := lt_of_le_of_lt (by exact_mod_cast hxy) hy
  rwa [← hi hx h e, ← hi hy h' e']

theorem agree_refl (D : Data) (n j : ℕ) (r : ℝ≥0) : Agree D n j j r := fun _ _ => ⟨rfl,fun _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩⟩

theorem Covers.later {D : Data} {V : Visits} {n j : ℕ} {u u' : ℝ≥0} {b : S12.Address} (h : Covers D V n j u b) (hu : (V b).start ≤ u') (h' : u' ≤ u) :
    Covers D V n j u' b := by
  obtain ⟨h1,-,r,h3,h4⟩ := h
  exact ⟨h1,hu,r,h'.trans_lt h3,h4⟩

/-- An address covers its own branch from its start on. -/
theorem covers_self {D : Data} {V : Visits} (a : S12.Address) {u r : ℝ≥0} (h : (V a).start ≤ u) (hu : u < r)
    (hr : (r : ℝ≥0∞) < life D (V a).caller (V a).goal) : Covers D V (V a).caller (V a).goal u a :=
  ⟨rfl,h,r,hu,hr,hr,agree_refl _ _ _ _⟩

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits} {n j m k : ℕ} {r ρ u₀ : ℝ≥0}

/-- **The change of time is a shift.** -/
theorem together (hL : Level w V) (hL' : Level w' V') (hR : Readouts W P O w V w' V') (hPO : onSphere P ⊆ onSphere O)
    (hM : Mates O w.2 V n j r w'.2 V' m k ρ) (hu : u₀ < r) (hP : ∀ x ∈ Icc u₀ r, track w.2 n j x ∈ onSphere P) :
    ∃ γ₀ : ℝ≥0, ∀ h : ℝ≥0, u₀ + h < r → γ₀ + h < ρ ∧ track w'.2 m k (γ₀ + h) = track w.2 n j (u₀ + h) := by
  have hi := hL.inj n hM.left j
  have hi' := hL'.inj m hM.right k
  have hl : ∀ x ≤ r, (x : ℝ≥0∞) < life w.2 n j := fun x hx => lt_of_le_of_lt (by exact_mod_cast hx) hM.alive
  -- every time of the first route has a partner
  have h1 : ∀ x, u₀ ≤ x → x < r → ∃ γ < ρ, track w'.2 m k γ = track w.2 n j x := fun x hx hxr => by
    have a1 := (before_iff hi (hl x hxr.le) (hl r le_rfl)).2 hxr.le
    have a2 := (before_iff hi (hl r le_rfl) (hl r le_rfl)).2 le_rfl
    obtain ⟨γ,γ',hγ,hγ',e,e'⟩ := ((hM.past _ (hPO (hP x ⟨hx,hxr.le⟩)) _ hM.inside).1 ⟨a1,a2⟩).1
    rw [hM.point] at e'
    obtain rfl := hi' hγ' hM.alive' e'
    refine ⟨γ,lt_of_le_of_ne hγ ?_,e⟩
    rintro rfl
    exact hxr.ne (hi (hl x hxr.le) (hl r le_rfl) (e.symm.trans hM.point.symm))
  obtain ⟨γ₀,g0,e0⟩ := h1 u₀ le_rfl hu
  refine ⟨γ₀,fun h hh => ?_⟩
  obtain ⟨γ,g,e⟩ := h1 (u₀ + h) le_self_add hh
  have la : ∀ {x}, x < ρ → (x : ℝ≥0∞) < life w'.2 m k := fun hx => lt_trans (by exact_mod_cast hx) hM.alive'
  have hle : γ₀ ≤ γ := by
    have a1 := (before_iff hi (hl u₀ hu.le) (hl _ hh.le)).2 le_self_add
    have a2 := (before_iff hi (hl _ hh.le) (hl r le_rfl)).2 hh.le
    have a3 := ((hM.past _ (hPO (hP u₀ ⟨le_rfl,hu.le⟩)) _ (hPO (hP _ ⟨le_self_add,hh.le⟩))).1 ⟨a1,a2⟩).1
    rw [← e0, ← e] at a3
    exact (before_iff hi' (la g0) (la g)).1 a3
  obtain ⟨h',rfl⟩ := exists_add_of_le hle
  have := (hR n j r m k ρ hM u₀ h γ₀ h' hh g e0.symm e.symm fun x hx => hP x ⟨hx.1,hx.2.trans hh.le⟩).1
  subst this
  exact ⟨g,e⟩

/-- **One address of the second tour follows the arc**, if a does so in the first. -/
theorem stays (hC' : Coverings w' V') (hB : Breaks P O w V w' V') (hM : Mates O w.2 V n j r w'.2 V' m k ρ) {a b : S12.Address} {γ₀ : ℝ≥0}
    (hP : ∀ x ∈ Icc u₀ r, track w.2 n j x ∈ onSphere P)
    (hγ : ∀ h : ℝ≥0, u₀ + h < r → γ₀ + h < ρ ∧ track w'.2 m k (γ₀ + h) = track w.2 n j (u₀ + h))
    (ha : ∀ x, u₀ ≤ x → x < r → Covers w.2 V n j x a) (hb : Covers w'.2 V' m k γ₀ b) :
    ∀ h : ℝ≥0, u₀ + h < r → Covers w'.2 V' m k (γ₀ + h) b := by
  intro h hh
  by_contra hn
  let T : Set ℝ≥0 := {x | ¬Covers w'.2 V' m k (γ₀ + x) b}
  have hT : BddBelow T := OrderBot.bddBelow T
  have hs : sInf T ≤ h := csInf_le hT hn
  have hsb : (V' b).start ≤ γ₀ := hb.2.1
  have hmem : sInf T ∈ T := by
    intro hc
    obtain ⟨c1,c2,x,c3,c4⟩ := id hc
    obtain ⟨y,hy,hyx⟩ : ∃ y ∈ T, γ₀ + y < x := by
      have : sInf T < x - γ₀ := lt_tsub_iff_left.2 c3
      obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt ⟨h,hn⟩ this
      exact ⟨y,hy,lt_tsub_iff_left.1 hy'⟩
    exact hy ⟨c1,hsb.trans le_self_add,x,hyx,c4⟩
  have hsr : u₀ + sInf T < r := lt_of_le_of_lt (by gcongr) hh
  have h0 : 0 < sInf T := by
    refine pos_iff_ne_zero.2 fun e => ?_
    rw [e] at hmem
    exact hmem (by rwa [add_zero])
  obtain ⟨g,e⟩ := hγ _ hsr
  obtain ⟨c,hc⟩ := hC'.covered m hM.right k _ (lt_trans (by exact_mod_cast g) hM.alive')
  have hme : Meet P O w.2 V n j (u₀ + sInf T) r w'.2 V' m k (γ₀ + sInf T) ρ := ⟨hM,hsr,g,e.symm,hP _ ⟨le_self_add,hsr.le⟩⟩
  have hu : u₀ < u₀ + sInf T := lt_add_of_pos_right _ h0
  have hne : (V a).start ≠ u₀ + sInf T := ((ha u₀ le_rfl (hu.trans hsr)).2.1.trans_lt hu).ne
  have hcs : (V' c).start < γ₀ + sInf T :=
    lt_of_le_of_ne hc.2.1 fun h => hne ((hB _ _ _ _ _ _ _ _ hme a c (ha _ hu.le hsr) hc).1.2 h)
  -- a little earlier both b and c follow the route
  have h1 : (V' c).start - γ₀ < sInf T := by
    rcases le_total (V' c).start γ₀ with hl | hl
    · rwa [tsub_eq_zero_of_le hl]
    · exact (tsub_lt_iff_left hl).2 hcs
  have hb1 : Covers w'.2 V' m k (γ₀ + ((V' c).start - γ₀)) b := by
    by_contra hx
    exact (not_lt.2 (csInf_le hT hx)) h1
  have hc1 : Covers w'.2 V' m k (γ₀ + ((V' c).start - γ₀)) c := hc.later le_add_tsub (by gcongr)
  obtain rfl := hC'.unique _ _ _ _ _ hb1 hc1
  exact hmem hc

end Two

end CriticalFK.P1552
