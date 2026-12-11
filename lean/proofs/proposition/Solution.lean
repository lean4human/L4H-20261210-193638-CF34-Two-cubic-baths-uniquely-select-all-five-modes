import Target

open Matrix
open scoped BigOperators

private abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Vec5 := Fin 5 → ℝ
private abbrev Params := Vec5 × Vec5 × Vec5

private lemma cubic (x : ℝ) : Jd 3 x = x ^ (3 : ℕ) := by
  unfold Jd
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma matrix_skew (ε F G : Vec5) (i j : Fin 5) :
    twoBathMatrix 3 ε F G j i = -twoBathMatrix 3 ε F G i j := by
  simp only [twoBathMatrix, cubic]
  ring

-- Signed Pfaffians of the four-by-four principal submatrices.
private noncomputable def minors (A : Mat5) : Vec5 :=
  ![A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3,
    A 0 3 * A 2 4 - A 0 2 * A 3 4 - A 0 4 * A 2 3,
    A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3,
    A 0 2 * A 1 4 - A 0 1 * A 2 4 - A 0 4 * A 1 2,
    A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2]

private lemma minors_kernel (A : Mat5) (h : ∀ i j, A j i = -A i j) :
    A *ᵥ minors A = 0 := by
  have hd (i : Fin 5) : A i i = 0 := by linarith [h i i]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, minors, hd,
    h 0 1, h 0 2, h 0 3, h 0 4, h 1 2, h 1 3, h 1 4, h 2 3, h 2 4, h 3 4] <;> ring

-- The last four equations recover all coordinates once the first is fixed.
private lemma kernel_first_coordinate (A : Mat5) (h : ∀ i j, A j i = -A i j)
    (hp : minors A 0 ≠ 0) (z : Vec5) (hz0 : z 0 = 0) (hz : A *ᵥ z = 0) :
    z = 0 := by
  have hd (i : Fin 5) : A i i = 0 := by linarith [h i i]
  have e1 := congrFun hz (1 : Fin 5)
  have e2 := congrFun hz (2 : Fin 5)
  have e3 := congrFun hz (3 : Fin 5)
  have e4 := congrFun hz (4 : Fin 5)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hd, hz0,
    h 1 2, h 1 3, h 1 4, h 2 3, h 2 4, h 3 4] at e1 e2 e3 e4
  have w1 : minors A 0 * z 1 = 0 := by
    simp only [minors, Matrix.cons_val_zero]
    linear_combination -(A 3 4) * e2 + A 2 4 * e3 - A 2 3 * e4
  have w2 : minors A 0 * z 2 = 0 := by
    simp only [minors, Matrix.cons_val_zero]
    linear_combination A 3 4 * e1 - A 1 4 * e3 + A 1 3 * e4
  have w3 : minors A 0 * z 3 = 0 := by
    simp only [minors, Matrix.cons_val_zero]
    linear_combination -(A 2 4) * e1 + A 1 4 * e2 - A 1 2 * e4
  have w4 : minors A 0 * z 4 = 0 := by
    simp only [minors, Matrix.cons_val_zero]
    linear_combination A 2 3 * e1 - A 1 3 * e2 + A 1 2 * e3
  funext i
  fin_cases i
  · exact hz0
  · exact (mul_eq_zero.mp w1).resolve_left hp
  · exact (mul_eq_zero.mp w2).resolve_left hp
  · exact (mul_eq_zero.mp w3).resolve_left hp
  · exact (mul_eq_zero.mp w4).resolve_left hp

private lemma kernel_vector_unique (A : Mat5) (h : ∀ i j, A j i = -A i j)
    (hp : minors A 0 ≠ 0) {x y : Vec5}
    (hx : A *ᵥ x = 0) (hy : A *ᵥ y = 0)
    (hsx : ∑ i, x i = 1) (hsy : ∑ i, y i = 1) : x = y := by
  let z : Vec5 := y 0 • x - x 0 • y
  have hz0 : z 0 = 0 := by
    change y 0 * x 0 - x 0 * y 0 = 0
    ring
  have hz : A *ᵥ z = 0 := by
    simp [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hy]
  have heq := kernel_first_coordinate A h hp z hz0 hz
  have hcoord (i : Fin 5) : y 0 * x i = x 0 * y i := by
    exact sub_eq_zero.mp (congrFun heq i)
  have hfirst : y 0 = x 0 := by
    calc
      y 0 = ∑ i, y 0 * x i := by rw [← Finset.mul_sum, hsx, mul_one]
      _ = ∑ i, x 0 * y i := Finset.sum_congr rfl (fun i _ => hcoord i)
      _ = x 0 := by rw [← Finset.mul_sum, hsy, mul_one]
  by_cases hy0 : y 0 = 0
  · have hz := kernel_first_coordinate A h hp y hy0 hy
    simp [hz] at hsy
  · funext i
    exact mul_left_cancel₀ hy0 (by simpa only [← hfirst] using hcoord i)

private lemma full_iff (A : Mat5) (η : Vec5) :
    SelVec A Finset.univ η ↔ (A *ᵥ η = 0 ∧ ∀ i, 0 < η i) := by
  unfold SelVec
  simp only [Finset.mem_univ, true_implies, not_true_eq_false, false_implies,
    implies_true, and_true]
  rw [funext_iff]
  exact forall_and

private lemma no_unselected (A : Mat5) (h : ∀ i j, A j i = -A i j)
    {x y : Vec5} (hx : A *ᵥ x = 0) (hpos : ∀ i, 0 < x i) {S : Finset (Fin 5)}
    (hy : SelVec A S y) : S = Finset.univ := by
  classical
  have hv : x ᵥ* A = 0 := by
    funext j
    have hj := congrFun hx j
    change ∑ i, x i * A i j = 0
    change ∑ i, A j i * x i = 0 at hj
    calc
      _ = -(∑ i, A j i * x i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [h j i]
        ring
      _ = 0 := by rw [hj, neg_zero]
  have hsum : ∑ i, x i * (A *ᵥ y) i = 0 := by
    change x ⬝ᵥ (A *ᵥ y) = 0
    rw [Matrix.dotProduct_mulVec, hv, zero_dotProduct]
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hnot
  have hnonpos (j : Fin 5) : x j * (A *ᵥ y) j ≤ 0 := by
    by_cases hj : j ∈ S
    · rw [(hy.1 j hj).1, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hpos j).le (hy.2 j hj).1.le
  have hneg : x i * (A *ᵥ y) i < 0 := mul_neg_of_pos_of_neg (hpos i) (hy.2 i hnot).1
  have hi : ∑ j : Fin 5, x j * (A *ᵥ y) j < ∑ _j : Fin 5, (0 : ℝ) :=
    Finset.sum_lt_sum (fun j _ => hnonpos j) ⟨i, Finset.mem_univ i, hneg⟩
  simp [hsum] at hi

private lemma selection_from_kernel (A : Mat5) (h : ∀ i j, A j i = -A i j)
    (hp : minors A 0 ≠ 0) {η : Vec5} (hη : A *ᵥ η = 0) (hpos : ∀ i, 0 < η i)
    (hs : ∑ i, η i = 1) : FiveModeUniqueSelection A := by
  have hfull := (full_iff A η).2 ⟨hη, hpos⟩
  refine ⟨?_, ⟨η, ⟨hfull, hs⟩, ?_⟩⟩
  · intro S
    constructor
    · rintro ⟨_, x, hx⟩
      exact no_unselected A h hη hpos hx
    · rintro rfl
      exact ⟨Finset.univ_nonempty, η, hfull⟩
  · intro x hx
    exact kernel_vector_unique A h hp ((full_iff A x).1 hx.1).1 hη hx.2 hs

private def validParameters : Set Params :=
  {p | StrictMono p.1 ∧ (∀ i, 0 < p.2.1 i) ∧ ∀ i, 0 < p.2.2 i}

private lemma open_forall {ι T : Type} [Finite ι] [TopologicalSpace T]
    (P : ι → T → Prop) (h : ∀ i, IsOpen {p | P i p}) :
    IsOpen {p | ∀ i, P i p} := by
  rw [show {p | ∀ i, P i p} = ⋂ i, {p | P i p} by ext p; simp]
  exact isOpen_iInter_of_finite h

private lemma validParameters_open : IsOpen validParameters := by
  have horder : IsOpen {p : Params | StrictMono p.1} := by
    change IsOpen {p : Params | ∀ i j : Fin 5, i < j → p.1 i < p.1 j}
    apply open_forall
    intro i
    apply open_forall
    intro j
    by_cases h : i < j
    · simpa [h] using
        (isOpen_lt (show Continuous (fun p : Params => p.1 i) by fun_prop)
          (show Continuous (fun p : Params => p.1 j) by fun_prop))
    · simp [h]
  have hF : IsOpen {p : Params | ∀ i, 0 < p.2.1 i} := by
    apply open_forall
    intro i
    exact isOpen_lt continuous_const (by fun_prop)
  have hG : IsOpen {p : Params | ∀ i, 0 < p.2.2 i} := by
    apply open_forall
    intro i
    exact isOpen_lt continuous_const (by fun_prop)
  exact horder.inter (hF.inter hG)

private noncomputable def bath (p : Params) : Mat5 := twoBathMatrix 3 p.1 p.2.1 p.2.2

private lemma bath_continuous (i j : Fin 5) :
    ContinuousOn (fun p : Params => bath p i j) validParameters := by
  have normalized (f : Params → Vec5) (hf : Continuous f)
      (hpos : ∀ p ∈ validParameters, ∀ k, 0 < f p k) (k : Fin 5) :
      ContinuousOn (fun p => normalizeW (f p) k) validParameters := by
    unfold normalizeW
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    exact ne_of_gt (Finset.sum_pos (fun l _ => hpos p hp l) Finset.univ_nonempty)
  have hF k := normalized (fun p => p.2.1) (by fun_prop) (fun _ hp => hp.2.1) k
  have hG k := normalized (fun p => p.2.2) (by fun_prop) (fun _ hp => hp.2.2) k
  simp only [bath, twoBathMatrix, cubic]
  exact (show ContinuousOn (fun p : Params => (p.1 j - p.1 i)^3) validParameters from by
    fun_prop).mul ((hF i |>.mul (hF j)).sub ((hG i).mul (hG j)))

private lemma minors_continuous (i : Fin 5) :
    ContinuousOn (fun p : Params => minors (bath p) i) validParameters := by
  fin_cases i <;> simp only [minors, Matrix.cons_val, Fin.reduceFinMk]
  · exact (((bath_continuous 1 2).mul (bath_continuous 3 4)).sub
      ((bath_continuous 1 3).mul (bath_continuous 2 4))).add
      ((bath_continuous 1 4).mul (bath_continuous 2 3))
  · exact (((bath_continuous 0 3).mul (bath_continuous 2 4)).sub
      ((bath_continuous 0 2).mul (bath_continuous 3 4))).sub
      ((bath_continuous 0 4).mul (bath_continuous 2 3))
  · exact (((bath_continuous 0 1).mul (bath_continuous 3 4)).sub
      ((bath_continuous 0 3).mul (bath_continuous 1 4))).add
      ((bath_continuous 0 4).mul (bath_continuous 1 3))
  · exact (((bath_continuous 0 2).mul (bath_continuous 1 4)).sub
      ((bath_continuous 0 1).mul (bath_continuous 2 4))).sub
      ((bath_continuous 0 4).mul (bath_continuous 1 2))
  · exact (((bath_continuous 0 1).mul (bath_continuous 2 3)).sub
      ((bath_continuous 0 2).mul (bath_continuous 1 3))).add
      ((bath_continuous 0 3).mul (bath_continuous 1 2))

private noncomputable def positiveRegion : Set Params :=
  {p ∈ validParameters | ∀ i, 0 < minors (bath p) i}

private lemma positiveRegion_open : IsOpen positiveRegion := by
  have hopen (i : Fin 5) :
      IsOpen {p ∈ validParameters | 0 < minors (bath p) i} := by
    exact (minors_continuous i).isOpen_inter_preimage validParameters_open isOpen_Ioi
  have heq : positiveRegion = {p | ∀ i : Fin 5, p ∈ validParameters ∧ 0 < minors (bath p) i} := by
    ext p
    constructor
    · rintro ⟨hp, hm⟩ i
      exact ⟨hp, hm i⟩
    · intro h
      exact ⟨(h 0).1, fun i => (h i).2⟩
  rw [heq]
  exact open_forall _ hopen

private lemma example_valid : (eps0, F0, G0) ∈ validParameters := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [eps0] at *
  · intro i
    fin_cases i <;> norm_num [F0]
  · intro i
    fin_cases i <;> norm_num [G0]

private lemma example_minors_positive (i : Fin 5) :
    0 < minors (bath (eps0, F0, G0)) i := by
  fin_cases i <;>
    norm_num [minors, bath, twoBathMatrix, cubic, normalizeW, eps0, F0, G0, Fin.sum_univ_succ]

private lemma example_eta_kernel : twoBathMatrix 3 eps0 F0 G0 *ᵥ eta0 = 0 := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, twoBathMatrix, cubic, normalizeW, eps0, F0, G0, eta0,
      Fin.sum_univ_succ]

private lemma example_eta_pos (i : Fin 5) : 0 < eta0 i := by
  fin_cases i <;> norm_num [eta0]

private lemma example_eta_sum : ∑ i, eta0 i = 1 := by
  norm_num [eta0, Fin.sum_univ_succ]

private lemma stable_selection (p : Params) (h : p ∈ positiveRegion) :
    FiveModeUniqueSelection (bath p) := by
  let A := bath p
  let v := minors A
  have hpos (i : Fin 5) : 0 < v i := h.2 i
  have hskew : ∀ i j, A j i = -A i j := matrix_skew p.1 p.2.1 p.2.2
  let t := ∑ i, v i
  have ht : 0 < t := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  let η : Vec5 := t⁻¹ • v
  have hk : A *ᵥ η = 0 := by
    simp [η, Matrix.mulVec_smul, v, minors_kernel A hskew]
  have hp (i : Fin 5) : 0 < η i := mul_pos (inv_pos.mpr ht) (hpos i)
  have hs : ∑ i, η i = 1 := by
    change ∑ i, t⁻¹ * v i = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  exact selection_from_kernel A hskew (hpos 0).ne' hk hp hs

theorem wishpool_solution : wishpool_target_prop := by
  let A := twoBathMatrix 3 eps0 F0 G0
  have hp : minors A 0 ≠ 0 := (example_minors_positive 0).ne'
  have hskew : ∀ i j, A j i = -A i j := matrix_skew eps0 F0 G0
  have hselect := selection_from_kernel A hskew hp example_eta_kernel example_eta_pos example_eta_sum
  refine ⟨hselect.1, ?_, positiveRegion, positiveRegion_open, ?_, ?_⟩
  · intro η
    constructor
    · intro hη
      exact kernel_vector_unique A hskew hp ((full_iff A η).1 hη.1).1
        example_eta_kernel hη.2 example_eta_sum
    · rintro rfl
      exact ⟨(full_iff A eta0).2 ⟨example_eta_kernel, example_eta_pos⟩, example_eta_sum⟩
  · exact ⟨(eps0, F0, G0), example_valid, example_minors_positive⟩
  · intro p hp
    exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, stable_selection p hp⟩
