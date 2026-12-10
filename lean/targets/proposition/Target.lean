import Mathlib

/-- Signed power `J_d(x) = |x|^d sgn(x)`, `J_d(0) = 0` (note.tex, Eq. (eq:matrix)). -/
noncomputable def Jd (d x : ℝ) : ℝ := Real.sign x * |x| ^ d

/-- Coordinate-sum normalization `f_i = F_i / ∑_j F_j` (note.tex, Eq. (eq:normalize)). -/
noncomputable def normalizeW {M : ℕ} (F : Fin M → ℝ) : Fin M → ℝ :=
  fun i => F i / ∑ j, F j

/-- Two-bath rate-asymmetry matrix `A^{(d)}_{ij} = J_d(ε_j-ε_i)(f_i f_j - g_i g_j)`
with `f = normalize F`, `g = normalize G` (note.tex, Eqs. (eq:matrix), (eq:normalize)). -/
noncomputable def twoBathMatrix {M : ℕ} (d : ℝ) (ε F G : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  fun i j => Jd d (ε j - ε i) *
    (normalizeW F i * normalizeW F j - normalizeW G i * normalizeW G j)

/-- Selection condition (note.tex, Eq. (eq:selection)): `(Aη)_i = 0, η_i > 0` for `i ∈ S`,
`(Aη)_i < 0, η_i = 0` for `i ∉ S`. -/
def SelVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (S : Finset (Fin M)) (η : Fin M → ℝ) : Prop :=
  (∀ i ∈ S, Matrix.mulVec A η i = 0 ∧ 0 < η i) ∧
  (∀ i ∉ S, Matrix.mulVec A η i < 0 ∧ η i = 0)

/-- A nonempty set `S` is selected if some vector `η` satisfies the selection condition. -/
def IsSelectedSet {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (S : Finset (Fin M)) : Prop :=
  S.Nonempty ∧ ∃ η : Fin M → ℝ, SelVec A S η

/-- Parameters of note.tex Eq. (eq:parameters): energies `(1,2,3,4,5)`; unnormalized weights
`F = (5,4,4,4,4)`, `G = (6,6,3,3,3)` (normalizing gives `f = (5,4,4,4,4)/21`,
`g = (6,6,3,3,3)/21`). -/
noncomputable def eps0 : Fin 5 → ℝ := ![1, 2, 3, 4, 5]
noncomputable def F0 : Fin 5 → ℝ := ![5, 4, 4, 4, 4]
noncomputable def G0 : Fin 5 → ℝ := ![6, 6, 3, 3, 3]

/-- Unique five-mode selection: the full set is the only selected set, and it has a unique
normalized selection vector. -/
def FiveModeUniqueSelection (A : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  (∀ S : Finset (Fin 5), IsSelectedSet A S ↔ S = Finset.univ) ∧
  ∃! η : Fin 5 → ℝ, SelVec A Finset.univ η ∧ ∑ i, η i = 1

/-- Occupation vector of note.tex Eq. (eq:occupation). -/
noncomputable def eta0 : Fin 5 → ℝ := ![14/100, 56/100, 21/100, 8/100, 1/100]

def wishpool_target_prop : Prop :=
  (∀ S : Finset (Fin 5), IsSelectedSet (twoBathMatrix 3 eps0 F0 G0) S ↔ S = Finset.univ) ∧
  (∀ η : Fin 5 → ℝ,
      (SelVec (twoBathMatrix 3 eps0 F0 G0) Finset.univ η ∧ ∑ i, η i = 1) ↔ η = eta0) ∧
  ∃ U : Set ((Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ)),
    IsOpen U ∧ U.Nonempty ∧
    ∀ p ∈ U, StrictMono p.1 ∧ (∀ i, 0 < p.2.1 i) ∧ (∀ i, 0 < p.2.2 i) ∧
      FiveModeUniqueSelection (twoBathMatrix 3 p.1 p.2.1 p.2.2)
