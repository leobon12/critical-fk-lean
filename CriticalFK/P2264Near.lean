import CriticalFK.P2264Path
import CriticalFK.P1681

/-! P2264, part 2: the facts used of one sample and one choice of marks (`Sure`), and: ring cuts drop out of a relation with readings which have none (`marks_off`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 P965 P1645 P1647 P1680 P2254
open P1681 (Word evalW numSum Piece Legit Clock Avoids Reach split num_split num_const ring_limits)
open S48 (TreeExists FanTheorem)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ}

/-- What is used of one sample and one choice of marks. -/
structure Sure (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  gen : Gen p ω h m
  way : Way p ω h m
  new : P2261.New p ω h m
  ring : P1681.Site p ω h m

theorem sure_ae (hT : TreeExists) (hF : FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Sure p z.1 h z.2 := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  filter_upwards [gen_ae hT hF hp hm h, way_ae hT hF hp hm h, P2261.new_ae hT hF hp hm h, hb, P1681.generic_ae p X.finite h] with z h1 h2 h3 h4 h5 ha
  exact ⟨h1 ha, h2 ha, h3 ha, ⟨(h1 ha).site.ready, h4, ha, (h1 ha).tame, h5⟩⟩

theorem all_true {ring : Bool} {y : ℕ → ℤ} (H : Seen ring (fun j => p.finite j ω) p.scale h m n y) : KK p ω h m n y := by
  induction H with
  | const n c => exact .const n c
  | low h1 h2 => exact .low h1 h2
  | source n => exact .source n
  | sub _ _ a b => exact .sub a b
  | congr _ e a => exact .congr a e
  | up h1 h2 h3 _ h4 a => exact .up h1 h2 h3 a h4
  | slice h1 h2 h3 h4 h5 => exact .slice rfl h2 h3 h4 h5
  | blue h1 h2 h3 h4 => exact .blue rfl h2 h3 h4
  | red h1 h2 h3 h4 => exact .red rfl h2 h3 h4
  | inner h1 h2 h3 h4 h5 => exact .inner rfl h2 h3 h4 h5

/-- A reading without ring cuts is a word. -/
theorem word_of {ring : Bool} (hr : ring = false) {y : ℕ → ℤ} (H : Seen ring (fun j => p.finite j ω) p.scale h m n y) :
    ∃ w : Word, (∀ a ∈ w, Clock h a.2) ∧ ∀ᶠ j in atTop, y j = evalW (p.finite j ω) (p.scale j) h m w := by
  induction H with
  | const n c => exact ⟨[(c, .one)], by simp [Clock], .of_forall fun j => by simp [evalW, P1681.Atom.num]⟩
  | @low n s t u ht hu => exact ⟨[(1, .low n t u s)], by simp [Clock, ht, hu], .of_forall fun j => by simp [evalW, P1681.Atom.num, lowAt]⟩
  | source n => exact ⟨[(1, .source n)], by simp [Clock], .of_forall fun j => by simp [evalW, P1681.Atom.num]⟩
  | sub _ _ ih ih' =>
    obtain ⟨w, h1, h2⟩ := ih
    obtain ⟨w', h1', h2'⟩ := ih'
    refine ⟨w ++ w'.map fun a => (-a.1, a.2), fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h1' a' ha'
    · filter_upwards [h2, h2'] with j a b
      rw [P1681.eval_append, P1681.eval_neg, a, b]; ring
  | congr _ e ih =>
    obtain ⟨w, h1, h2⟩ := ih
    exact ⟨w, h1, by filter_upwards [h2, e] with j a b; rw [← b, a]⟩
  | up _ _ _ _ _ ih => exact ih
  | slice h1 => rw [hr] at h1; cases h1
  | blue h1 => rw [hr] at h1; cases h1
  | red h1 => rw [hr] at h1; cases h1
  | inner h1 => rw [hr] at h1; cases h1

/-- **Ring cuts drop out of a relation.** -/
theorem marks_off (S : P1681.Site p ω h m) {y : ℕ → ℤ} (hy : K0 p ω h m n y) : ∀ (N : ℕ) (l : List Piece), l.length ≤ N → (∀ a ∈ l, Legit p ω h n a) →
    Fixed (fun j => y j + numSum (p.finite j ω) (p.scale j) h m l) → ∀ᶠ j in atTop, numSum (p.finite j ω) (p.scale j) h m l = 0 := by
  obtain ⟨w, hw, ey⟩ := word_of rfl hy
  have hP := S.ready.base.scale
  have h0 := S.tame n _ hy
  intro N
  induction N with
  | zero =>
    intro l hl _ _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact .of_forall fun j => rfl
  | succ N ih =>
    intro l hl hleg hfix
    rcases l with _ | ⟨a₀, l'⟩
    · exact .of_forall fun j => rfl
    set l := a₀ :: l' with hlst
    have hmem : a₀ ∈ l := List.mem_cons_self
    have ha₀ := hleg a₀ hmem
    obtain ⟨lo, hi, k, ht⟩ := ha₀.2.1
    let Q : Piece → Prop := fun a => ∃ lo' hi', a.2.2.2 = .mark lo' hi' k
    set T := l.filter fun a => ¬ Q a with hT
    have hTleg : ∀ a ∈ T, Legit p ω h n a := fun a ha => hleg a (List.mem_filter.1 ha).1
    set E : ℤ := ((l.filter fun a => Q a).map fun a => a.1).sum with hE
    have hsum : ∀ j, numSum (p.finite j ω) (p.scale j) h m l =
        E * (P1681.ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) + numSum (p.finite j ω) (p.scale j) h m T := fun j => by
      rw [num_split _ _ Q l, num_const _ _ (P1681.ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) (l.filter fun a => Q a) fun a ha => ?_]
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      obtain ⟨lo', hi', h3⟩ := of_decide_eq_true h2
      exact_mod_cast S.same ha₀ (hleg a h1) ht h3 j
    by_cases hE0 : E = 0
    · have hlen : T.length ≤ N := by
        have h1 : T.length < l.length := by
          refine List.length_filter_lt_length_iff_exists.2 ⟨a₀, hmem, ?_⟩
          simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
          exact ⟨lo, hi, ht⟩
        omega
      simp only [hsum, hE0, zero_mul, zero_add] at hfix ⊢
      exact ih T hlen hTleg hfix
    exfalso
    obtain ⟨c0, hc0⟩ := h0.limit hP
    obtain ⟨L, hL1, hL2⟩ := S.sum T hTleg
    obtain ⟨⟨r, hr, hc, -⟩, -, -⟩ := id ha₀
    obtain ⟨y', hy', hy1, hy2⟩ := ring_limits S.ready S.slice S.legal hr hc
    obtain ⟨t0, t1, t2⟩ := S.times ha₀
    have hlim : Tendsto (fun j => ((y j + numSum (p.finite j ω) (p.scale j) h m l : ℤ) : ℝ) / p.scale j) atTop
        (𝓝 (c0 + L + E * (y' * mosaicTime m a₀.2.2.2))) :=
      ((hc0.add hL1).add ((hy2 a₀.2.1 a₀.2.2.2 t0 t1).const_mul (E : ℝ))).congr fun j => by rw [hsum]; push_cast; ring
    have hz : c0 + L + E * (y' * mosaicTime m a₀.2.2.2) = 0 := tendsto_nhds_unique hlim (fixed_limit hP hfix)
    obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hy'
    refine S.free w (T.map fun a => (a.1, a.2.2)) E a₀.2.2.1 lo hi k η (fun a ha => ?_) (fun a ha => ?_) hE0 (t2 lo hi k ht) (by exact_mod_cast hη) ⟨?_, ?_⟩
    · have h1 := hw a ha
      obtain ⟨e, a⟩ := a
      cases a with
      | low n t u s => exact ⟨S.clock ha₀ ht h1.1, S.clock ha₀ ht h1.2⟩
      | _ => trivial
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have h2 := of_decide_eq_true (List.mem_filter.1 ha').2
      exact fun lo' hi' h3 => h2 ⟨lo', hi', h3⟩
    · rw [← hz]
      refine ((hc0.add hL2).add ((hy1.mul_const (mosaicTime m a₀.2.2.2)).const_mul (E : ℝ))).congr' (ey.mono fun j hj => ?_)
      rw [ht]; unfold P1681.rest; rw [hj]; ring
    · exact (hy1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le

end CriticalFK.P2264
