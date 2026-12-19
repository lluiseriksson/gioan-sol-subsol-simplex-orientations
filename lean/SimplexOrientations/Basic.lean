/-
  Pure-Init Lean 4.36.0 formalization of the finite algebraic cores and
  general dominance inequality supporting the resolution of Gioan, Sol,
  and Subsol (2016, arXiv:1602.01641) Conjectures 1 and 2.

  Author: Lluis Eriksson
  Zero external dependencies (Init-only), zero sorry, zero native_decide.
-/

namespace SimplexOrientations

abbrev Vec2 := Int × Int
abbrev Vec3 := Int × Int × Int
abbrev Vec4 := Int × Int × Int × Int
abbrev Vec5 := Int × Int × Int × Int × Int

def det2 (a b : Vec2) : Int :=
  a.1 * b.2 - a.2 * b.1

def det3 (a b c : Vec3) : Int :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1)
  - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1)
  + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

def cross3 (a b : Vec3) : Vec3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

/-- Exact 4x4 determinant with first row (1, 1, 1, 1) and rows r0, r1, r2. -/
def detAffine4 (r0 r1 r2 : Vec4) : Int :=
  let a0 := r0.2.1 - r0.1; let a1 := r0.2.2.1 - r0.1; let a2 := r0.2.2.2 - r0.1
  let b0 := r1.2.1 - r1.1; let b1 := r1.2.2.1 - r1.1; let b2 := r1.2.2.2 - r1.1
  let c0 := r2.2.1 - r2.1; let c1 := r2.2.2.1 - r2.1; let c2 := r2.2.2.2 - r2.1
  det3 (a0, a1, a2) (b0, b1, b2) (c0, c1, c2)

/-- Exact 5x5 determinant with first row (1, 1, 1, 1, 1) and rows r0, r1, r2, r3,
    computed by subtracting column 0 from columns 1..4 and Laplace expansion on rows (r0, r1). -/
def detAffine5 (r0 r1 r2 r3 : Vec5) : Int :=
  let a0 := r0.2.1 - r0.1; let a1 := r0.2.2.1 - r0.1; let a2 := r0.2.2.2.1 - r0.1; let a3 := r0.2.2.2.2 - r0.1
  let b0 := r1.2.1 - r1.1; let b1 := r1.2.2.1 - r1.1; let b2 := r1.2.2.2.1 - r1.1; let b3 := r1.2.2.2.2 - r1.1
  let c0 := r2.2.1 - r2.1; let c1 := r2.2.2.1 - r2.1; let c2 := r2.2.2.2.1 - r2.1; let c3 := r2.2.2.2.2 - r2.1
  let d0 := r3.2.1 - r3.1; let d1 := r3.2.2.1 - r3.1; let d2 := r3.2.2.2.1 - r3.1; let d3 := r3.2.2.2.2 - r3.1
  let m01 := c0 * d1 - c1 * d0
  let m02 := c0 * d2 - c2 * d0
  let m03 := c0 * d3 - c3 * d0
  let m12 := c1 * d2 - c2 * d1
  let m13 := c1 * d3 - c3 * d1
  let m23 := c2 * d3 - c3 * d2
  (a0 * b1 - a1 * b0) * m23
  - (a0 * b2 - a2 * b0) * m13
  + (a0 * b3 - a3 * b0) * m12
  + (a1 * b2 - a2 * b1) * m03
  - (a1 * b3 - a3 * b1) * m02
  + (a2 * b3 - a3 * b2) * m01

/-! ### Part 1: Cycle-contraction positive-cone core for ALL dimensions d >= 4 -/

def G1 : Fin 3 → Vec3
  | ⟨0, _⟩ => (-1, 1, 0)
  | ⟨1, _⟩ => (0, -1, 0)
  | ⟨2, _⟩ => (0, 0, -1)

def G2 : Fin 3 → Vec3
  | ⟨0, _⟩ => (0, -1, 0)
  | ⟨1, _⟩ => (0, -1, 1)
  | ⟨2, _⟩ => (1, -1, 0)

def G3 : Fin 3 → Vec3
  | ⟨0, _⟩ => (-1, 0, 1)
  | ⟨1, _⟩ => (-1, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1)

/-- Transform v to coordinates in basis U (rows = G1): v * U^{-1}. -/
def toBasisU (v : Vec3) : Vec3 :=
  (-v.1, -v.1 - v.2.1, -v.2.2)

/-- Transform coordinates c in basis U back to standard coordinates: c * U. -/
def fromBasisU (c : Vec3) : Vec3 :=
  (-c.1, c.1 - c.2.1, -c.2.2)

theorem basis_U_det : det3 (G1 0) (G1 1) (G1 2) = -1 := by decide

theorem basis_U_inv_left (v : Vec3) : fromBasisU (toBasisU v) = v := by
  rcases v with ⟨x, y, z⟩
  simp [toBasisU, fromBasisU]
  omega

theorem basis_U_inv_right (c : Vec3) : toBasisU (fromBasisU c) = c := by
  rcases c with ⟨x, y, z⟩
  simp [toBasisU, fromBasisU]
  omega

theorem cross_products_in_zero_one :
    ∀ (j k : Fin 3),
      let cp := cross3 (toBasisU (G3 k)) (toBasisU (G2 j))
      (cp.1 = 0 ∨ cp.1 = 1) ∧ (cp.2.1 = 0 ∨ cp.2.1 = 1) ∧ (cp.2.2 = 0 ∨ cp.2.2 = 1) := by
  decide

theorem all_27_generator_dets_in_zero_one :
    ∀ (i j k : Fin 3),
      let d := det3 (G1 i) (G2 j) (G3 k)
      d = 0 ∨ d = 1 := by
  decide

/-- Full 7-element contracted row sets R1, R2, R3 (first 3 coordinates of the sum-zero 4-vectors). -/
def R1 : Fin 7 → Vec3
  | ⟨0, _⟩ => (-1, 1, 0)
  | ⟨1, _⟩ => (-1, 1, -1)
  | ⟨2, _⟩ => (-1, 0, 0)
  | ⟨3, _⟩ => (-1, 0, 0)
  | ⟨4, _⟩ => (0, -1, 0)
  | ⟨5, _⟩ => (0, 0, -1)
  | ⟨6, _⟩ => (0, 0, 0)

def R2 : Fin 7 → Vec3
  | ⟨0, _⟩ => (0, -1, 1)
  | ⟨1, _⟩ => (0, -1, 0)
  | ⟨2, _⟩ => (1, -1, 0)
  | ⟨3, _⟩ => (1, -1, 0)
  | ⟨4, _⟩ => (0, 0, 0)
  | ⟨5, _⟩ => (0, -1, 1)
  | ⟨6, _⟩ => (0, -1, 0)

def R3 : Fin 7 → Vec3
  | ⟨0, _⟩ => (-1, 1, 0)
  | ⟨1, _⟩ => (-1, 0, 1)
  | ⟨2, _⟩ => (0, 0, 1)
  | ⟨3, _⟩ => (0, 0, 1)
  | ⟨4, _⟩ => (-1, 1, 1)
  | ⟨5, _⟩ => (-1, 0, 2)
  | ⟨6, _⟩ => (-1, 0, 1)

def coneComb (G : Fin 3 → Vec3) (c0 c1 c2 : Nat) : Vec3 :=
  let a := G 0; let b := G 1; let c := G 2
  ((c0 : Int) * a.1 + (c1 : Int) * b.1 + (c2 : Int) * c.1,
   (c0 : Int) * a.2.1 + (c1 : Int) * b.2.1 + (c2 : Int) * c.2.1,
   (c0 : Int) * a.2.2 + (c1 : Int) * b.2.2 + (c2 : Int) * c.2.2)

theorem cone_decomp_R1 :
    ∀ i : Fin 7,
      let c := toBasisU (R1 i)
      0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2 := by
  decide

theorem cone_decomp_R3 :
    ∀ i : Fin 7,
      R3 i = coneComb G3 0 1 0 ∨ R3 i = coneComb G3 1 0 0 ∨ R3 i = coneComb G3 0 0 1 ∨
      R3 i = coneComb G3 0 1 1 ∨ R3 i = coneComb G3 1 0 1 := by
  decide

theorem all_343_contracted_dets_in_0123 :
    ∀ (i j k : Fin 7),
      let d := det3 (R1 i) (R2 j) (R3 k)
      0 ≤ d ∧ d ≤ 3 := by
  decide

/-! ### Part 2: 2x2 cycle-contraction core for (a1, b1) and (a2, b3) across ALL d >= 4 -/

def B2_a1b1 : Fin 5 → Vec2
  | ⟨0, _⟩ => (0, -1)
  | ⟨1, _⟩ => (1, -1)
  | ⟨2, _⟩ => (1, -1)
  | ⟨3, _⟩ => (0, 0)
  | ⟨4, _⟩ => (0, -1)

def B3_a1b1 : Fin 5 → Vec2
  | ⟨0, _⟩ => (-1, 1)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (0, 0)
  | ⟨3, _⟩ => (-1, 1)
  | ⟨4, _⟩ => (-1, 0)

def B1_a2b3 : Fin 5 → Vec2
  | ⟨0, _⟩ => (-1, 1)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)
  | ⟨4, _⟩ => (0, 0)

def B2_a2b3 : Fin 5 → Vec2
  | ⟨0, _⟩ => (0, -1)
  | ⟨1, _⟩ => (1, -1)
  | ⟨2, _⟩ => (1, -1)
  | ⟨3, _⟩ => (0, 0)
  | ⟨4, _⟩ => (0, -1)

theorem a1b1_2x2_dets_in_neg1_0 :
    ∀ (i j : Fin 5),
      let d := det2 (B2_a1b1 i) (B3_a1b1 j)
      d = -1 ∨ d = 0 := by
  decide

theorem a2b3_2x2_dets_in_0_1 :
    ∀ (i j : Fin 5),
      let d := det2 (B1_a2b3 i) (B2_a2b3 j)
      d = 0 ∨ d = 1 := by
  decide

/-! ### Part 3: Direct exhaustive 256-cut certification of C_4 and non-fixity at every vertex -/

def cutVec5 (perm : List Nat) (t : Nat) : Vec5 :=
  let upper := perm.drop (t + 1)
  (if upper.contains 0 then 1 else 0,
   if upper.contains 1 then 1 else 0,
   if upper.contains 2 then 1 else 0,
   if upper.contains 3 then 1 else 0,
   if upper.contains 4 then 1 else 0)

def cutVec4 (perm : List Nat) (t : Nat) : Vec4 :=
  let upper := perm.drop (t + 1)
  (if upper.contains 0 then 1 else 0,
   if upper.contains 1 then 1 else 0,
   if upper.contains 2 then 1 else 0,
   if upper.contains 3 then 1 else 0)

def C4_row : Fin 4 → List Nat
  | ⟨0, _⟩ => [0, 1, 2, 3, 4]
  | ⟨1, _⟩ => [2, 1, 4, 3, 0]
  | ⟨2, _⟩ => [0, 2, 4, 3, 1]
  | ⟨3, _⟩ => [3, 0, 2, 1, 4]

def C4_cutDet (t0 t1 t2 t3 : Fin 4) : Int :=
  detAffine5
    (cutVec5 (C4_row 0) t0.val)
    (cutVec5 (C4_row 1) t1.val)
    (cutVec5 (C4_row 2) t2.val)
    (cutVec5 (C4_row 3) t3.val)

theorem C4_all_256_cuts_in_0123 :
    ∀ (t0 t1 t2 t3 : Fin 4),
      0 ≤ C4_cutDet t0 t1 t2 t3 ∧ C4_cutDet t0 t1 t2 t3 ≤ 3 := by
  decide

theorem C4_witness_cut_one :
    C4_cutDet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ = 1 := by
  decide

/-- Induced 3D configuration obtained from a 4D configuration by deleting vertex delV and row delB. -/
def inducedRow4 (perm : List Nat) (delV : Nat) : List Nat :=
  (perm.filter (· != delV)).map (fun x => if x < delV then x else x - 1)

def inducedRows4 (rows : Fin 4 → List Nat) (delV : Nat) (delB : Fin 4) : Fin 3 → List Nat :=
  fun k =>
    let orig : Fin 4 :=
      if k.val < delB.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
    inducedRow4 (rows orig) delV

def inducedCutDet4 (rows : Fin 4 → List Nat) (delV : Nat) (delB : Fin 4) (s0 s1 s2 : Fin 3) : Int :=
  let ir := inducedRows4 rows delV delB
  detAffine4 (cutVec4 (ir 0) s0.val) (cutVec4 (ir 1) s1.val) (cutVec4 (ir 2) s2.val)

/-- For every vertex v in {0,1,2,3,4} of C_4, there exists a coordinate b(v) and two
    3-tuples of cuts yielding strictly positive and strictly negative 4x4 induced cut determinants. -/
theorem C4_every_vertex_has_nonfixed_projection :
    ∀ v : Fin 5,
      ∃ (b : Fin 4) (p0 p1 p2 n0 n1 n2 : Fin 3),
        inducedCutDet4 C4_row v.val b p0 p1 p2 > 0 ∧
        inducedCutDet4 C4_row v.val b n0 n1 n2 < 0 := by
  decide

/-! ### Part 4: Direct certification of N_4 (non-fixed yet all 8 extreme projections fixed) -/

def N4_row : Fin 4 → List Nat
  | ⟨0, _⟩ => [0, 1, 2, 3, 4]
  | ⟨1, _⟩ => [0, 2, 4, 3, 1]
  | ⟨2, _⟩ => [2, 0, 1, 4, 3]
  | ⟨3, _⟩ => [3, 2, 0, 1, 4]

def get5 (v : Vec5) : Nat → Int
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2.1
  | _ => v.2.2.2.2

def satisfiesOrder5 (perm : List Nat) (v : Vec5) : Bool :=
  match perm with
  | [a, b, c, d, e] =>
      decide (get5 v a < get5 v b) &&
      decide (get5 v b < get5 v c) &&
      decide (get5 v c < get5 v d) &&
      decide (get5 v d < get5 v e)
  | _ => false

def X_pos_rows : Fin 4 → Vec5
  | ⟨0, _⟩ => (0, 1, 2, 12, 13)
  | ⟨1, _⟩ => (0, 13, 1, 12, 2)
  | ⟨2, _⟩ => (1, 11, 0, 13, 12)
  | ⟨3, _⟩ => (11, 12, 1, 0, 13)

def X_neg_rows : Fin 4 → Vec5
  | ⟨0, _⟩ => (0, 2, 3, 4, 5)
  | ⟨1, _⟩ => (0, 5, 1, 4, 3)
  | ⟨2, _⟩ => (1, 2, 0, 5, 4)
  | ⟨3, _⟩ => (3, 4, 2, 0, 5)

theorem N4_opposite_sign_realizations :
    (∀ k : Fin 4, satisfiesOrder5 (N4_row k) (X_pos_rows k) = true) ∧
    (∀ k : Fin 4, satisfiesOrder5 (N4_row k) (X_neg_rows k) = true) ∧
    detAffine5 (X_pos_rows 0) (X_pos_rows 1) (X_pos_rows 2) (X_pos_rows 3) = 2128 ∧
    detAffine5 (X_neg_rows 0) (X_neg_rows 1) (X_neg_rows 2) (X_neg_rows 3) = -322 := by
  decide

def isPosFixedInduced4 (rows : Fin 4 → List Nat) (delV : Nat) (delB : Fin 4) : Prop :=
  (∀ (s0 s1 s2 : Fin 3), 0 ≤ inducedCutDet4 rows delV delB s0 s1 s2) ∧
  (∃ (s0 s1 s2 : Fin 3), 0 < inducedCutDet4 rows delV delB s0 s1 s2)

def isNegFixedInduced4 (rows : Fin 4 → List Nat) (delV : Nat) (delB : Fin 4) : Prop :=
  (∀ (s0 s1 s2 : Fin 3), inducedCutDet4 rows delV delB s0 s1 s2 ≤ 0) ∧
  (∃ (s0 s1 s2 : Fin 3), inducedCutDet4 rows delV delB s0 s1 s2 < 0)

def isFixedInduced4 (rows : Fin 4 → List Nat) (delV : Nat) (delB : Fin 4) : Prop :=
  isPosFixedInduced4 rows delV delB ∨ isNegFixedInduced4 rows delV delB

theorem N4_all_8_extreme_projections_fixed :
    isFixedInduced4 N4_row 0 ⟨0, by decide⟩ ∧
    isFixedInduced4 N4_row 4 ⟨0, by decide⟩ ∧
    isFixedInduced4 N4_row 0 ⟨1, by decide⟩ ∧
    isFixedInduced4 N4_row 1 ⟨1, by decide⟩ ∧
    isFixedInduced4 N4_row 2 ⟨2, by decide⟩ ∧
    isFixedInduced4 N4_row 3 ⟨2, by decide⟩ ∧
    isFixedInduced4 N4_row 3 ⟨3, by decide⟩ ∧
    isFixedInduced4 N4_row 4 ⟨3, by decide⟩ := by
  refine ⟨Or.inr (by unfold isNegFixedInduced4; decide),
          Or.inl (by unfold isPosFixedInduced4; decide),
          Or.inl (by unfold isPosFixedInduced4; decide),
          Or.inl (by unfold isPosFixedInduced4; decide),
          Or.inr (by unfold isNegFixedInduced4; decide),
          Or.inr (by unfold isNegFixedInduced4; decide),
          Or.inr (by unfold isNegFixedInduced4; decide),
          Or.inr (by unfold isNegFixedInduced4; decide)⟩

/-! ### Part 5: General all-dimension multilinear dominance inequality (Theorem 1 core) -/

private theorem pow_pos_of_pos (m : Nat) (hm : 0 < m) : ∀ k : Nat, 0 < m ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := pow_pos_of_pos m hm k
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih hm

/-- For every dimension d >= 1, positive leading coefficient c0 >= 1, and nonnegative
    remainder bound R >= 0, setting M = R + 2 ensures c0 * M^d > R * M^(d-1). -/
theorem multilinear_dominance_pos (d c0 R : Nat) (hd : 1 ≤ d) (hc : 1 ≤ c0) :
    R * (R + 2) ^ (d - 1) < c0 * (R + 2) ^ d := by
  have hpow_pos : 0 < (R + 2) ^ (d - 1) := pow_pos_of_pos (R + 2) (by omega) (d - 1)
  have hdeq : (R + 2) ^ d = (R + 2) ^ (d - 1) * (R + 2) := by
    cases d with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  rw [hdeq]
  have h1 : R < R + 2 := by omega
  have h2 : R * (R + 2) ^ (d - 1) < (R + 2) * (R + 2) ^ (d - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 hpow_pos
  have h3 : (R + 2) * (R + 2) ^ (d - 1) = (R + 2) ^ (d - 1) * (R + 2) :=
    Nat.mul_comm _ _
  have h4 : 1 * ((R + 2) ^ (d - 1) * (R + 2)) ≤ c0 * ((R + 2) ^ (d - 1) * (R + 2)) :=
    Nat.mul_le_mul_right _ hc
  omega

end SimplexOrientations
