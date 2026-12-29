import CriticalFK.P1399Block

/-! P1399: the product bound for one separated list of levels, for independent cells with
prescribed raw moves. The rings of the seams avoid the retained blocks. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08

variable (e : PassageCase) (r P : ℤ → ℝ)

/-- Level `j` lies well inside level `i`. -/
def Sep (i j : ℤ) : Prop := outerCut e (r j) false ≤ innerCut e (r i) ∧
  outerCut e (r j) true ≤ innerCut e (r i) ∧ seamFar e (P j) < seamNear e (P i)

theorem sep_blk {i j : ℤ} (h : Sep e r P i j ∨ Sep e r P j i) (t k : ℕ)
    (hi : InBlk e (r i) t k) (hj : InBlk e (r j) t k) : False := by
  unfold Sep at h; unfold InBlk at hi hj; omega

/-- Good levels whose rings avoid the retained blocks. -/
def Adm (J : Finset ℤ) (T : SegmentTrace) (t : ℕ) : Prop :=
  (∀ i ∈ J, Good e (r i) (P i) T t) ∧ (e.kind = .positive →
    ∀ i ∈ J, ∀ j ∈ J, ¬ InBlk e (r j) t (apOf e (r i) T t).step)

def gain (J : Finset ℤ) (F : ℤ → P577.MainContents → ℝ≥0∞) (T : SegmentTrace) (t : ℕ) : ℝ≥0∞ :=
  if Adm e r P J T t then ∏ i ∈ J, F i (contents e (r i) (P i) T t) else 0

def tr {W : ℕ} (p : ℕ) (x : Fin W → Cell) : SegmentTrace := cells p (List.ofFn x)

theorem tr_len {W : ℕ} (p : ℕ) (x : Fin W → Cell) : (tr p x).steps.length = W := by simp [tr, cells]

theorem tr_get {W : ℕ} {p : ℕ} {x : Fin W → Cell} {u : ℕ} {y : Cell} (h : (tr p x).steps[u]? = some y) :
    ∃ hu : u < W, x ⟨u, hu⟩ = y := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  have hu : u < W := by rwa [tr_len] at h1
  exact ⟨hu, by rw [← h2]; simp [tr, cells]⟩

theorem cond_ae {W : ℕ} (v : Fin W → RawMove) (hv : ∀ j, P509.mv (v j) ≠ 0) :
    ∀ᵐ b ∂(Measure.pi fun j => condCell (v j)), ∀ j, rawOf (b j) = v j := by
  have := fun j => cond_prob (hv j)
  rw [ae_iff_of_countable]
  intro b hb j
  by_contra hj
  apply hb
  rw [Measure.pi_singleton]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have := cond_atom (hv j) (b j)
  rw [ite_eq_right hj] at this
  exact (mul_eq_zero.1 this).resolve_left (hv j)

/-- One factor, with the raw positions frozen. -/
def fac (F : ℤ → P577.MainContents → ℝ≥0∞) (T₀ : SegmentTrace) (W t : ℕ) (i : ℤ)
    (x : Fin W → Cell) (s : Seam) : ℝ≥0∞ :=
  if h : outerCut e (r i) false ≤ t ∧ t + outerCut e (r i) true ≤ W then
    F i (asm e (r i) (rd₁ e (r i) h.1 h.2 x) (rd₂ e (r i) h.2 x) (offsOf e (r i) T₀ t) s) else 0

theorem fac_on (F : ℤ → P577.MainContents → ℝ≥0∞) (T₀ : SegmentTrace) (W t : ℕ) (i : ℤ) (s : Seam) :
    On (blk e (r i) W t) fun x => fac e r F T₀ W t i x s := by
  unfold fac
  by_cases h : outerCut e (r i) false ≤ t ∧ t + outerCut e (r i) true ≤ W
  · simp only [dite_eq_left h]
    exact asm_on e (r i) h.1 h.2 (F i) _ s
  · simp only [dite_eq_right h]
    exact fun _ _ _ => rfl

theorem fac_mean (F : ℤ → P577.MainContents → ℝ≥0∞) (T₀ : SegmentTrace) (W t : ℕ) (i : ℤ)
    (hF : ∀ c, ∫⁻ s in coarse ⁻¹' {c}, F i s ∂ref e (r i) (P i) ≤ ref e (r i) (P i) (coarse ⁻¹' {c}))
    (hF0 : ∀ s, ref e (r i) (P i) (coarse ⁻¹' {coarse s}) = 0 → F i s = 0)
    (v : Fin W → RawMove) (hv : ∀ j, P509.mv (v j) ≠ 0) :
    ∫⁻ x, ∫⁻ s, fac e r F T₀ W t i x s ∂seamLaw e (r i) (P i) ∂(Measure.pi fun j => condCell (v j)) ≤ 1 := by
  unfold fac
  by_cases h : outerCut e (r i) false ≤ t ∧ t + outerCut e (r i) true ≤ W
  · simp only [dite_eq_left h]
    exact factor_le e (r i) (P i) h.1 h.2 (F i) hF hF0 v hv _
  · simp only [dite_eq_right h, lintegral_zero]
    exact zero_le

theorem fac_eq (F : ℤ → P577.MainContents → ℝ≥0∞) {W p t : ℕ} (x x₀ : Fin W → Cell)
    (hr : ∀ j, rawOf (x j) = rawOf (x₀ j)) (i : ℤ) (hg : Good e (r i) (P i) (tr p x) t) :
    F i (contents e (r i) (P i) (tr p x) t) =
      fac e r F (tr p x₀) W t i x (contents e (r i) (P i) (tr p x) t).2.2.2.1 := by
  have h : outerCut e (r i) false ≤ t ∧ t + outerCut e (r i) true ≤ W := by
    have := hg.2.2.2.1
    rw [tr_len] at this
    exact ⟨hg.2.2.1, this⟩
  have hw : raws (tr p x).steps = raws (tr p x₀).steps := by
    simp only [tr, cells, raws, List.map_ofFn]
    congr 1; funext j; exact hr j
  unfold fac
  rw [dite_eq_left h, ← (raw_reads e (r i) (T := tr p x) (T' := tr p x₀) rfl hw t).2.2.1,
    ← contents_asm e (r i) (P i) h.1 h.2 (tr p x) x rfl]

theorem core_other (hk : e.kind ≠ .positive) (J : Finset ℤ) (F : ℤ → P577.MainContents → ℝ≥0∞)
    (hF : ∀ i ∈ J, ∀ c, ∫⁻ s in coarse ⁻¹' {c}, F i s ∂ref e (r i) (P i) ≤
      ref e (r i) (P i) (coarse ⁻¹' {c}))
    (hF0 : ∀ i ∈ J, ∀ s, ref e (r i) (P i) (coarse ⁻¹' {coarse s}) = 0 → F i s = 0)
    (hs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Sep e r P i j ∨ Sep e r P j i) {W : ℕ} (p t : ℕ)
    (v : Fin W → RawMove) (hv : ∀ j, P509.mv (v j) ≠ 0) (x₀ : Fin W → Cell)
    (hx₀ : ∀ j, rawOf (x₀ j) = v j) :
    ∫⁻ x, gain e r P J F (tr p x) t ∂(Measure.pi fun j => condCell (v j)) ≤ 1 := by
  have hp := fun j => cond_prob (hv j)
  calc _ ≤ ∫⁻ x, ∏ i ∈ J, fac e r F (tr p x₀) W t i x none ∂(Measure.pi fun j => condCell (v j)) := by
        refine lintegral_mono_ae ((cond_ae v hv).mono fun x hx => ?_)
        unfold gain
        split_ifs with h
        · refine le_of_eq (Finset.prod_congr rfl fun i hi => ?_)
          rw [fac_eq e r P F x x₀ (fun j => (hx j).trans (hx₀ j).symm) i (h.1 i hi), no_seam e _ _ hk]
        · exact zero_le
    _ = ∏ i ∈ J, ∫⁻ x, fac e r F (tr p x₀) W t i x none ∂(Measure.pi fun j => condCell (v j)) :=
        prod_dep _ J (fun i => blk e (r i) W t) (fun i hi j hj hij => Finset.disjoint_left.2
          fun k hk hk' => sep_blk e r P (hs i hi j hj hij) t k (Finset.mem_filter.1 hk).2
            (Finset.mem_filter.1 hk').2) _ fun i _ => fac_on e r F _ W t i none
    _ ≤ 1 := by
        refine Finset.prod_le_one fun i hi => ?_
        refine le_trans (le_of_eq ?_) (fac_mean e r P F (tr p x₀) W t i (hF i hi) (hF0 i hi) v hv)
        have : seamLaw e (r i) (P i) = Measure.dirac none := by
          change (if _ then _ else _) = _; rw [ite_eq_right hk]
        simp only [this, lintegral_dirac]

theorem core : ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧ ∀ (e : PassageCase) (r P : ℤ → ℝ),
    (e.kind = .positive → e.half.forward = false) →
    (0 ≤ e.regime.D ∧ 10 * e.regime.D < e.regime.exterior) →
    ∀ (J : Finset ℤ) (F : ℤ → P577.MainContents → ℝ≥0∞),
    (∀ i ∈ J, ∀ c, ∫⁻ s in coarse ⁻¹' {c}, F i s ∂ref e (r i) (P i) ≤
      ref e (r i) (P i) (coarse ⁻¹' {c})) →
    (∀ i ∈ J, ∀ s, ref e (r i) (P i) (coarse ⁻¹' {coarse s}) = 0 → F i s = 0) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Sep e r P i j ∨ Sep e r P j i) →
    (∀ i ∈ J, 1 ≤ seamNear e (P i) ∧ seamNear e (P i) ≤ seamFar e (P i)) →
    ∀ {W : ℕ} (p t : ℕ) (v : Fin W → RawMove), (∀ j, P509.mv (v j) ≠ 0) →
    ∫⁻ x, gain e r P J F (tr p x) t ∂(Measure.pi fun j => condCell (v j)) ≤ C ^ J.card := by
  obtain ⟨C, hC1, hC, hring⟩ := ring_chunks
  refine ⟨C, hC1, hC, fun e r P hf hD J F hF hF0 hs hn W p t v hv => ?_⟩
  have hp := fun j => cond_prob (hv j)
  have hCJ : 1 ≤ C ^ J.card := one_le_pow₀ hC1
  by_cases hx : ∃ x₀ : Fin W → Cell, (∀ j, rawOf (x₀ j) = v j) ∧ Adm e r P J (tr p x₀) t
  swap
  · refine le_of_eq_of_le ((lintegral_congr_ae ((cond_ae v hv).mono fun x hx' => ?_)).trans
      lintegral_zero) zero_le
    exact ite_eq_right fun h => hx ⟨x, hx', h⟩
  obtain ⟨x₀, hx₀, hg₀, hcf⟩ := hx
  by_cases hk : e.kind = .positive
  swap
  · exact (core_other e r P hk J F hF hF0 hs p t v hv x₀ hx₀).trans hCJ
  specialize hf hk
  specialize hcf hk
  rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · refine (lintegral_mono (g := fun _ => 1) fun x => ?_).trans (by simp)
    unfold gain; split_ifs <;> simp
  set T₀ := tr p x₀
  set H₀ := labelOf e T₀ t
  have hst : ∀ i ∈ J, (apOf e (r i) T₀ t).step < W := fun i hi => by
    obtain ⟨y, hy, -⟩ := good_seam e _ _ (hg₀ i hi) hk hf hD
    exact (tr_get hy).1
  let u : ℤ → Fin W := fun i => if h : (apOf e (r i) T₀ t).step < W then ⟨_, h⟩ else ⟨_, hst i₀ hi₀⟩
  have hu : ∀ i ∈ J, (u i : ℕ) = (apOf e (r i) T₀ t).step := fun i hi => by
    simp only [u, dite_eq_left (hst i hi)]
  let M : Fin W → ℕ := fun w => cornerOf T₀ w H₀ (v w)
  let chunk : ℤ → Cell → Seam := fun i y => seamOf e (P i) (M (u i)) y
  -- the numbers of the ring
  have hnum : ∀ i ∈ J, (v (u i)).2 = ((runsOf (x₀ (u i))).length : ℤ) - 2 ∧
      10 * seamFar e (P i) + 1 ≤ M (u i) ∧
      M (u i) + 10 * seamFar e (P i) + 2 ≤ (runsOf (x₀ (u i))).length := fun i hi => by
    obtain ⟨y, hy, h2, -, h4, h5⟩ := good_seam e _ _ (hg₀ i hi) hk hf hD
    obtain ⟨hw, hy'⟩ := tr_get hy
    have hui : u i = ⟨_, hw⟩ := Fin.ext (hu i hi)
    have hM : M (u i) = cornerOf T₀ (apOf e (r i) T₀ t).step H₀ (rawOf y) := by
      simp only [M, hui, ← hx₀, hy']
    rw [hM, ← hx₀, hui, hy']
    exact ⟨h2, h4, h5⟩
  calc _ ≤ ∫⁻ x, ∏ i ∈ J, fac e r F T₀ W t i x (chunk i (x (u i)))
          ∂(Measure.pi fun j => condCell (v j)) := by
        refine lintegral_mono_ae ((cond_ae v hv).mono fun x hx => ?_)
        unfold gain
        split_ifs with h
        · refine le_of_eq (Finset.prod_congr rfl fun i hi => ?_)
          have hr : ∀ j, rawOf (x j) = rawOf (x₀ j) := fun j => (hx j).trans (hx₀ j).symm
          rw [fac_eq e r P F x x₀ hr i (h.1 i hi)]
          congr 1
          obtain ⟨y, hy, -, h3, -, -⟩ := good_seam e _ _ (h.1 i hi) hk hf hD
          have hw : raws (tr p x).steps = raws T₀.steps := by
            simp only [T₀, tr, cells, raws, List.map_ofFn]
            congr 1; funext j; exact hr j
          obtain ⟨a1, a2, -, a4⟩ := raw_reads e (r i) (T := tr p x) (T' := T₀) rfl hw t
          obtain ⟨hw', hy'⟩ := tr_get hy
          have hui : u i = ⟨_, hw'⟩ := Fin.ext ((hu i hi).trans (congrArg Aperture.step a2.symm))
          rw [h3, a4, a1]
          simp only [chunk, M, hui, hy', ← hx, H₀]
        · exact zero_le
    _ ≤ C ^ J.card * ∏ i ∈ J, ∫⁻ x, ∫⁻ s, fac e r F T₀ W t i x s ∂seamLaw e (r i) (P i)
          ∂(Measure.pi fun j => condCell (v j)) := by
        refine seam_block _ J (fun i => blk e (r i) W t) u (fun i hi j hj hij => Finset.disjoint_left.2
          fun k hk hk' => sep_blk e r P (hs i hi j hj hij) t k (Finset.mem_filter.1 hk).2
            (Finset.mem_filter.1 hk').2) (fun i hi j hj hmem => ?_) chunk
          (fun i => seamLaw e (r i) (P i)) _ (fun i _ s => fac_on e r F _ W t i s) hC1 ?_
        · have := (Finset.mem_filter.1 hmem).2
          rw [hu i hi] at this
          exact hcf i hi j hj this
        · intro w hw h
          have hw2 : w ∈ J.image u := by convert hw
          obtain ⟨i₁, hi₁, hiw⟩ := Finset.mem_image.1 hw2
          set J' := J.filter fun i => u i = w with hJ'
          have hne : J'.Nonempty := ⟨i₁, Finset.mem_filter.2 ⟨hi₁, hiw⟩⟩
          obtain ⟨i₂, hi₂, hmax⟩ := Finset.exists_max_image J' (fun i => seamFar e (P i)) hne
          set K := (runsOf (x₀ w)).length
          have hnum' : ∀ i ∈ J', (v w).2 = (K : ℤ) - 2 ∧ 10 * seamFar e (P i) + 1 ≤ M w ∧
              M w + 10 * seamFar e (P i) + 2 ≤ K := fun i hi => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
            have := hnum i h1
            rwa [h2] at this
          have hv' : v w = ((v w).1, (K : ℤ) - 2) := Prod.ext rfl (hnum' i₂ hi₂).1
          have hlaw : ∀ i, seamLaw e (r i) (P i) =
              pairLaw (nS e (P i)) (-(seamFar e (P i) : ℤ)) (seamNear e (P i)) := fun i => by
            change (if _ then _ else _) = _; rw [ite_eq_left hk]; rfl
          have h2 := hnum' i₂ hi₂
          have hv0 := hv w
          rw [hv'] at hv0
          have key := hring (v w).1 K (by omega) hv0 J' (fun i => M (u i) - seamFar e (P i))
            (fun i => M (u i) + seamNear e (P i)) (fun i => nS e (P i))
            (fun i => -(seamFar e (P i) : ℤ)) (fun i => (seamNear e (P i) : ℤ))
            (M w - seamFar e (P i₂)) (M w + seamFar e (P i₂) + 1) (by omega) (by omega)
            (fun i hi => by
              have h3 := hnum' i hi
              have h4 := hmax i hi
              obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hi
              have h7 := hn i h5
              simp only [h6, nS]
              omega)
            (fun i hi j hj hij => by
              have h3 := hnum' i hi
              have h3' := hnum' j hj
              obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hi
              obtain ⟨h5', h6'⟩ := Finset.mem_filter.1 hj
              have h7 := hn i h5
              have h7' := hn j h5'
              have h8 := hs i h5 j h5' hij
              simp only [h6, h6', nS]
              unfold Sep at h8
              omega) h
          have hJJ : ∀ d : DecidablePred fun i => u i = w, @Finset.filter ℤ (fun i => u i = w) d J = J' :=
            fun d => by rw [hJ']; congr
          simp only [hlaw]
          rw [← hv'] at key
          rw [hJJ]
          exact key
    _ ≤ C ^ J.card * 1 := mul_le_mul_right (Finset.prod_le_one fun i hi =>
        fac_mean e r P F T₀ W t i (hF i hi) (hF0 i hi) v hv) _
    _ = C ^ J.card := mul_one _

end CriticalFK.P1399
