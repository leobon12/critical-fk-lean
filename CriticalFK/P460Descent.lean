import CriticalFK.P460Walk

/-! P460: the descent along one side of a line. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open MoT.S12G (shore_not_half)
open scoped ENNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201

/-- The closed cell of a node, in the closed half-plane. -/
def CC (ν : Nd) (ω : Om) : Set Sph := TT.ch ν ω '' closure half

/-- `ν` is a final node which exists. -/
abbrev Lf (ω : Om) (ν : Nd) : Prop := TT.bd NN ω ν

/-- The final cells avoid the boundary of the half-plane. -/
def Rim (ω : Om) : Prop := ∀ κ, Lf ω κ → CC κ ω ⊆ half

/-- The points where the line of a node touches the side `s` of the node. -/
def Hit (s : Side) (μ : Nd) (ω : Om) : Set Sph := TT.ch μ ω '' ((ω μ).trace ∩ shore s)

/-! ### Fresh copies -/

theorem ty_app {π : Nd} (h : ty0 p0 π = P0) : ∀ κ, ty0 p0 (κ ++ π) = ty0 p0 κ
  | [] => h
  | i :: κ => by show p0.nx (ty0 p0 (κ ++ π)) i.1 = _; rw [ty_app h κ]; rfl

theorem sub_same {π : Nd} (h : ty0 p0 π = P0) : sub TT π = TT := by
  have h1 : (fun κ => TT.S (κ ++ π)) = TT.S := funext fun κ => by
    show p0.St (ty0 p0 (κ ++ π)) = p0.St (ty0 p0 κ); rw [ty_app h]
  have h2 : TT.vl π = TT.x0 := by rw [T0_vl, h]; rfl
  unfold sub; rw [h1, h2]

theorem nn_iff (κ : Nd) : κ ∈ NN ↔ ¬ p0.Leaf (ty0 p0 κ) := by
  show ¬ (κ ≠ [] ∧ p0.Leaf (ty0 p0 κ)) ↔ _
  constructor
  · intro h hl
    refine h ⟨?_, hl⟩
    rintro rfl; exact nlP hl
  · exact fun h h' => h h'.2

theorem tl_nil {A : Set Nd} : ∀ {κ π : Nd}, tl A (κ ++ π) → tl A π
  | [], _, h => h
  | _ :: κ, _, h => tl_nil (κ := κ) h.1

theorem lf_app {ω : Om} {π : Nd} (h : ty0 p0 π = P0) {κ : Nd} : Lf ω (κ ++ π) → Lf (sb π ω) κ := by
  have key : ∀ κ, tl NN (κ ++ π) → tl NN κ := fun κ => by
    induction κ with
    | nil => exact fun _ => trivial
    | cons i κ ih =>
      exact fun h' => ⟨ih h'.1, (nn_iff κ).2 (by rw [← ty_app h]; exact (nn_iff _).1 h'.2)⟩
  rintro ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨key κ h1, fun h' => h2 ((nn_iff _).2 (by rw [ty_app h]; exact (nn_iff κ).1 h'))⟩, ?_⟩
  have := ((sub_ex TT π ω κ).1 h3).2
  rwa [sub_same h] at this

theorem cc_app {ω : Om} {π : Nd} (h : ty0 p0 π = P0) (κ : Nd) :
    CC (κ ++ π) ω = TT.ch π ω '' CC κ (sb π ω) := by
  unfold CC
  rw [sub_ch, sub_same h, image_comp]

/-- An almost sure property of the tree holds below every node with the constant value 0. -/
theorem ae_below {q : Om → Prop} (h : ∀ᵐ ω ∂TT.P, q ω) : ∀ᵐ ω ∂TT.P, ∀ π, ty0 p0 π = P0 → q (sb π ω) :=
  ae_all_iff.2 fun π => by
    by_cases hπ : ty0 p0 π = P0
    · have h1 := map_sb tt_ok π
      rw [sub_same hπ] at h1
      rw [← h1] at h
      exact (ae_of_ae_map (meas_sb π).aemeasurable h).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h' => absurd h' hπ

/-! ### One step -/

variable {ω : Om}

theorem cc_cons (i : Ix) (μ : Nd) : CC (i :: μ) ω = TT.ch μ ω '' ((TT.S μ).kid i (ω μ) '' closure half) :=
  image_comp _ _ _

theorem cc_sub (i : Ix) (μ : Nd) : CC (i :: μ) ω ⊆ CC μ ω := by
  rw [cc_cons]; exact image_mono (image_subset_iff.2 ((tt_ok μ).gd i _).maps_cl)

theorem cc_app_sub (μ : Nd) : ∀ κ, CC (κ ++ μ) ω ⊆ CC μ ω
  | [] => subset_rfl
  | i :: κ => (cc_sub i (κ ++ μ)).trans (cc_app_sub μ κ)

/-- A point of a closed child on a side of the parent. -/
theorem step (hG : Geo ω) {μ : Nd} (hl : ¬ p0.Leaf (ty0 p0 μ)) {i : Ix} (hi : ω μ ∈ (TT.S μ).ok i) {s : Side}
    {z : Sph} (hz : z ∈ CC (i :: μ) ω) (hs : z ∈ TT.ch μ ω '' shore s) :
    z ∈ TT.ch (i :: μ) ω '' shore s ∧ (i.1 ≠ s → z ∈ Hit s μ ω) ∧ (Off (ty0 p0 μ) s → i.1 = s) := by
  rw [cc_cons] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', e⟩ := hs
  have hcl : w ∈ closure half := by
    obtain ⟨y, hy, rfl⟩ := hw; exact ((tt_ok μ).gd i _).maps_cl hy
  obtain rfl : w' = w := (tt_ok.gd μ ω).inj (Lib.N5_3Fin.shore_subset hw') hcl e
  have hS := hG.sg μ hl
  have opp : i.1 ≠ s → s = i.1.opp := fun h => by
    revert h; cases i.1 <;> cases s <;> simp [Side.opp]
  have lift : ∀ {t}, w' ∈ (TT.S μ).kid i (ω μ) '' shore t → TT.ch μ ω w' ∈ TT.ch (i :: μ) ω '' shore t := by
    rintro t ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  refine ⟨?_, fun h => ⟨w', ⟨hS.touch i hi w' hw (opp h ▸ hw'), hw'⟩, rfl⟩, fun ho => ?_⟩
  · by_cases h : i.1 = s
    · exact lift (h ▸ hS.lg.own i hi w' hw (h ▸ hw'))
    · have h1 := opp h
      exact lift (h1 ▸ hS.tr i hi w' hw (hS.touch i hi w' hw (h1 ▸ hw')))
  · by_contra h
    have h1 := opp h
    refine disjoint_left.1 (hG.miss μ s hl ho i hi ?_) hw hw'
    rw [h1]; cases i.1 <;> rfl

theorem off_rt (s : Side) : Off (rt s) s := by cases s <;> simp [Off, rt]
theorem off3 (s : Side) : Off (st3 s) s := by cases s <;> simp [Off, st3]
theorem off1 (s : Side) : Off (st1 s) s.opp := by cases s <;> simp [Off, st1, Side.opp]

theorem ne_opp {s t : Side} (h : t ≠ s) : t = s.opp := by
  revert h; cases t <;> cases s <;> simp [Side.opp]

theorem leaf_end {κ μ : Nd} (h : Lf ω (κ ++ μ)) (hl : p0.Leaf (ty0 p0 μ)) : κ = [] := by
  rcases List.eq_nil_or_concat κ with rfl | ⟨κ', i, rfl⟩
  · rfl
  · exfalso
    have h1 : tl NN (i :: μ) := by
      have := h.1.1
      rw [List.concat_eq_append, List.append_assoc] at this
      exact tl_nil this
    exact (nn_iff μ).1 h1.2 hl

theorem lf_step {κ : Nd} {i : Ix} {μ : Nd} (h : Lf ω (κ ++ (i :: μ))) : ω μ ∈ (TT.S μ).ok i :=
  ((sub_ex TT (i :: μ) ω κ).1 h.2).1.2

theorem st_ne (s : Side) : st0 s ≠ st3 s ∧ st1 s ≠ st3 s ∧ st2 s ≠ st3 s := by
  cases s <;> simp [st0, st1, st2, st3]

/-- Below a node with the constant value 0 no final cell touches the boundary of the node. -/
theorem rim_node (hR : ∀ π, ty0 p0 π = P0 → Rim (sb π ω)) {π κ : Nd} (hπ : ty0 p0 π = P0) (h : Lf ω (κ ++ π))
    {z : Sph} (hz : z ∈ CC (κ ++ π) ω) {s : Side} (hs : z ∈ TT.ch π ω '' shore s) : False := by
  rw [cc_app hπ] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', e⟩ := hs
  have h1 := hR π hπ κ (lf_app hπ h) hw
  obtain rfl := (tt_ok.gd π ω).inj (Lib.N5_3Fin.shore_subset hw') (subset_closure h1) e
  exact shore_not_half hw' h1

/-- **The descent**: a final cell which touches the side `s` of a node of one of the four stages has the value `∓2λ`, and it
touches the side where a line of the tree touches it. -/
theorem descent (hG : Geo ω) (hR : ∀ π, ty0 p0 π = P0 → Rim (sb π ω)) (s : Side) {z : Sph} (κ : Nd) :
    ∀ μ, (ty0 p0 μ = st0 s ∨ ty0 p0 μ = st1 s ∨ ty0 p0 μ = st2 s ∨ ty0 p0 μ = st3 s) → Lf ω (κ ++ μ) →
      z ∈ CC (κ ++ μ) ω → z ∈ TT.ch μ ω '' shore s →
      ty0 p0 (κ ++ μ) = fin s ∧ (ty0 p0 μ ≠ st3 s → ∃ μ', ¬ p0.Leaf (ty0 p0 μ') ∧ z ∈ Hit s μ' ω) := by
  have nl : ∀ {μ}, (ty0 p0 μ = st0 s ∨ ty0 p0 μ = st1 s ∨ ty0 p0 μ = st2 s ∨ ty0 p0 μ = st3 s) →
      ¬ p0.Leaf (ty0 p0 μ) := fun {μ} h => by
    rcases h with h | h | h | h <;> rw [h]
    exacts [nl0 s, nl1 s, nl2 s, nl3 s]
  obtain ⟨n0, n1, n2⟩ := st_ne s
  induction κ using List.reverseRecOn with
  | nil => exact fun μ hμ hL _ _ => absurd (not_not.1 hL.1.2).2 (nl hμ)
  | append_singleton κ i ih =>
    intro μ hμ hL hz hs
    have e : κ ++ [i] ++ μ = κ ++ (i :: μ) := by rw [List.append_assoc]; rfl
    rw [e] at hL hz ⊢
    obtain ⟨a, b, c⟩ := step hG (nl hμ) (lf_step hL) (cc_app_sub _ _ hz) hs
    have hnx : ty0 p0 (i :: μ) = p0.nx (ty0 p0 μ) i.1 := rfl
    have hit : i.1 ≠ s → ∃ μ', ¬ p0.Leaf (ty0 p0 μ') ∧ z ∈ Hit s μ' ω := fun h => ⟨μ, nl hμ, b h⟩
    rcases hμ with h | h | h | h
    · by_cases hi : i.1 = s
      · rw [h, hi, nx0] at hnx
        have := ih (i :: μ) (Or.inr (Or.inl hnx)) hL hz a
        exact ⟨this.1, fun _ => this.2 (hnx ▸ n1)⟩
      · refine ⟨?_, fun _ => hit hi⟩
        rw [h, ne_opp hi, nx0'] at hnx
        exact (ih (i :: μ) (Or.inr (Or.inr (Or.inr hnx))) hL hz a).1
    · by_cases hi : i.1 = s
      · rw [h, hi, nx1] at hnx
        have := ih (i :: μ) (Or.inr (Or.inr (Or.inl hnx))) hL hz a
        exact ⟨this.1, fun _ => this.2 (hnx ▸ n2)⟩
      · rw [h, ne_opp hi, nx1'] at hnx
        exact (rim_node hR hnx hL hz a).elim
    · by_cases hi : i.1 = s
      · rw [h, hi, nx2] at hnx
        have := ih (i :: μ) (Or.inr (Or.inl hnx)) hL hz a
        exact ⟨this.1, fun _ => this.2 (hnx ▸ n1)⟩
      · refine ⟨?_, fun _ => hit hi⟩
        rw [h, ne_opp hi, nx2'] at hnx
        obtain rfl := leaf_end hL (hnx ▸ leaf_fin s)
        exact hnx
    · refine ⟨?_, fun h' => absurd h h'⟩
      rw [h, c (h ▸ off3 s), nx3] at hnx
      obtain rfl := leaf_end hL (hnx ▸ leaf_fin s)
      exact hnx

/-- **Final cells which touch the first line**: the value is `-2λ` on the left and `2λ` on the right of the line. -/
theorem touch_first (hG : Geo ω) (hR : ∀ π, ty0 p0 π = P0 → Rim (sb π ω)) {κ : Nd} {i : Ix} (hL : Lf ω (κ ++ [i]))
    {z : Sph} (hz : z ∈ CC (κ ++ [i]) ω) (ht : z ∈ (ω []).trace) :
    ty0 p0 (κ ++ [i]) = fin i.1.opp ∧ ∃ μ', ¬ p0.Leaf (ty0 p0 μ') ∧ z ∈ Hit i.1.opp μ' ω := by
  have hS := hG.sg [] nlP
  have hi : ω [] ∈ (TT.S []).ok i := lf_step hL
  have h1 : z ∈ TT.ch [i] ω '' shore i.1.opp := by
    have h2 := cc_app_sub _ _ hz
    exact hS.tr i hi z h2 ht
  have ho : i.1.opp.opp = i.1 := by cases i.1 <;> rfl
  have hty : ty0 p0 [i] = rt i.1.opp := by
    show p0.nx P0 i.1 = _
    conv_lhs => rw [← ho]
    exact nx_root _
  rcases List.eq_nil_or_concat κ with rfl | ⟨κ', j, rfl⟩
  · exact absurd (not_not.1 hL.1.2).2 (by rw [show ([] : Nd) ++ [i] = [i] from rfl, hty]; exact nl_rt _)
  have e : κ'.concat j ++ [i] = κ' ++ (j :: [i]) := by rw [List.concat_eq_append, List.append_assoc]; rfl
  rw [e] at hL hz ⊢
  obtain ⟨a, -, c⟩ := step hG (by rw [hty]; exact nl_rt _) (lf_step hL) (cc_app_sub _ _ hz) h1
  have hj : ty0 p0 (j :: [i]) = st0 i.1.opp := by
    show p0.nx (ty0 p0 [i]) j.1 = _
    rw [c (hty ▸ off_rt _), hty, nx_rt]
  have := descent hG hR i.1.opp κ' _ (Or.inl hj) hL hz a
  exact ⟨this.1, this.2 (hj ▸ (st_ne _).1)⟩

/-- A final cell is off the first line. -/
theorem off_first (hG : Geo ω) {κ : Nd} (hL : Lf ω κ) {z : Sph} (hz : z ∈ TT.ch κ ω '' half) :
    z ∉ (ω []).trace := by
  rcases List.eq_nil_or_concat κ with rfl | ⟨κ', i, rfl⟩
  · exact absurd (not_not.1 hL.1.2).2 nlP
  rw [List.concat_eq_append] at hL hz
  have hi : ω [] ∈ (TT.S []).ok i := lf_step hL
  rw [show κ' ++ [i] = κ' ++ [i] from rfl, sub_ch, image_comp] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : w ∈ half := by
    obtain ⟨y, hy, rfl⟩ := hw; exact ((sub_ok tt_ok [i]).gd κ' _).maps hy
  exact ((hG.sg [] nlP).off i hi w hw').2

end CriticalFK.P460
