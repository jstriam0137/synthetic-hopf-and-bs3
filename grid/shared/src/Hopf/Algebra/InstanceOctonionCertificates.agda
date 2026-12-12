{-# OPTIONS --safe --cubical #-}
-- The exact eight-dimensional integral table from hopf_cubical_closure.tex.
-- Its norm theorem is a checked commutative-ring proof, specialized to Z.
-- This file supplies algebraic input; separation/grid geometry is separate.
module Hopf.Algebra.InstanceOctonionCertificates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as VP
import Cubical.Algebra.Ring.BigOps as RingBigOps
open import Cubical.Data.List using (List; _∷_; [])
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Int
import Cubical.Data.FinData as F
import Cubical.Algebra.Ring.Properties as RingProperties
import Hopf.Algebra.InstanceMatrixGramNorm
import Hopf.Algebra.InstanceCommutativeRingCertificates

module Orthogonal8 {ℓ : Level} (R : CommRing ℓ) where
  open CommRingStr (snd R)

  record Vector8 : Type ℓ where
    constructor vec8
    field v0 v1 v2 v3 v4 v5 v6 v7 : fst R
  open Vector8 public

  vector-path : {x y : Vector8} →
    v0 x ≡ v0 y →
    v1 x ≡ v1 y →
    v2 x ≡ v2 y →
    v3 x ≡ v3 y →
    v4 x ≡ v4 y →
    v5 x ≡ v5 y →
    v6 x ≡ v6 y →
    v7 x ≡ v7 y →
    x ≡ y
  vector-path p0 p1 p2 p3 p4 p5 p6 p7 i =
    vec8 (p0 i) (p1 i) (p2 i) (p3 i) (p4 i) (p5 i) (p6 i) (p7 i)

  add-vector : Vector8 → Vector8 → Vector8
  add-vector (vec8 x0 x1 x2 x3 x4 x5 x6 x7) (vec8 y0 y1 y2 y3 y4 y5 y6 y7) =
    vec8 (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) (x4 + y4) (x5 + y5) (x6 + y6) (x7 + y7)

  unit-vector : Vector8
  unit-vector = vec8 1r 0r 0r 0r 0r 0r 0r 0r



  norm : Vector8 → fst R
  norm (vec8 x0 x1 x2 x3 x4 x5 x6 x7) =
    x0 · x0 + x1 · x1 + x2 · x2 + x3 · x3 + x4 · x4 + x5 · x5 + x6 · x6 + x7 · x7

  multiply : Vector8 → Vector8 → Vector8
  multiply (vec8 x0 x1 x2 x3 x4 x5 x6 x7) (vec8 y0 y1 y2 y3 y4 y5 y6 y7) =
    vec8
      (x0 · y0 - x1 · y1 - x2 · y2 - x3 · y3 - x4 · y4 - x5 · y5 - x6 · y6 - x7 · y7)
      (x0 · y1 + x1 · y0 + x2 · y3 - x3 · y2 + x4 · y5 - x5 · y4 - x6 · y7 + x7 · y6)
      (x0 · y2 - x1 · y3 + x2 · y0 + x3 · y1 + x4 · y6 + x5 · y7 - x6 · y4 - x7 · y5)
      (x0 · y3 + x1 · y2 - x2 · y1 + x3 · y0 + x4 · y7 - x5 · y6 + x6 · y5 - x7 · y4)
      (x0 · y4 - x1 · y5 - x2 · y6 - x3 · y7 + x4 · y0 + x5 · y1 + x6 · y2 + x7 · y3)
      (x0 · y5 + x1 · y4 - x2 · y7 + x3 · y6 - x4 · y1 + x5 · y0 - x6 · y3 + x7 · y2)
      (x0 · y6 + x1 · y7 + x2 · y4 - x3 · y5 - x4 · y2 + x5 · y3 + x6 · y0 - x7 · y1)
      (x0 · y7 - x1 · y6 + x2 · y5 + x3 · y4 - x4 · y3 - x5 · y2 + x6 · y1 + x7 · y0)

  private
    module G = Hopf.Algebra.InstanceMatrixGramNorm.GramNorm R
    module C = Hopf.Algebra.InstanceCommutativeRingCertificates.Certificates R
    module T = RingProperties.RingTheory (CommRing→Ring R)
    module S = RingBigOps.Sum (CommRing→Ring R)

    pattern f0 = F.zero
    pattern f1 = F.suc f0
    pattern f2 = F.suc f1
    pattern f3 = F.suc f2
    pattern f4 = F.suc f3
    pattern f5 = F.suc f4
    pattern f6 = F.suc f5
    pattern f7 = F.suc f6

    coordinateN : Vector8 → ℕ → fst R
    coordinateN x 0 = v0 x
    coordinateN x 1 = v1 x
    coordinateN x 2 = v2 x
    coordinateN x 3 = v3 x
    coordinateN x 4 = v4 x
    coordinateN x 5 = v5 x
    coordinateN x 6 = v6 x
    coordinateN x 7 = v7 x
    coordinateN x _ = 0r

    coordinates : Vector8 → F.Fin 8 → fst R
    coordinates x i = coordinateN x (F.toℕ i)

    -- Only the signed coordinate table is specific to the octonions.
    -- The Gram certificate below is checked by a generic sum normalizer.
    open V using (Vec) renaming (_∷_ to _∷ᵥ_; [] to []ᵥ)
    open C using (Signed; positive; negative)

    matrix-table : Vec (Vec (Signed ℕ) 8) 8
    matrix-table =
      (positive 0 ∷ᵥ negative 1 ∷ᵥ negative 2 ∷ᵥ negative 3 ∷ᵥ
       negative 4 ∷ᵥ negative 5 ∷ᵥ negative 6 ∷ᵥ negative 7 ∷ᵥ []ᵥ) ∷ᵥ
      (positive 1 ∷ᵥ positive 0 ∷ᵥ negative 3 ∷ᵥ positive 2 ∷ᵥ
       negative 5 ∷ᵥ positive 4 ∷ᵥ positive 7 ∷ᵥ negative 6 ∷ᵥ []ᵥ) ∷ᵥ
      (positive 2 ∷ᵥ positive 3 ∷ᵥ positive 0 ∷ᵥ negative 1 ∷ᵥ
       negative 6 ∷ᵥ negative 7 ∷ᵥ positive 4 ∷ᵥ positive 5 ∷ᵥ []ᵥ) ∷ᵥ
      (positive 3 ∷ᵥ negative 2 ∷ᵥ positive 1 ∷ᵥ positive 0 ∷ᵥ
       negative 7 ∷ᵥ positive 6 ∷ᵥ negative 5 ∷ᵥ positive 4 ∷ᵥ []ᵥ) ∷ᵥ
      (positive 4 ∷ᵥ positive 5 ∷ᵥ positive 6 ∷ᵥ positive 7 ∷ᵥ
       positive 0 ∷ᵥ negative 1 ∷ᵥ negative 2 ∷ᵥ negative 3 ∷ᵥ []ᵥ) ∷ᵥ
      (positive 5 ∷ᵥ negative 4 ∷ᵥ positive 7 ∷ᵥ negative 6 ∷ᵥ
       positive 1 ∷ᵥ positive 0 ∷ᵥ positive 3 ∷ᵥ negative 2 ∷ᵥ []ᵥ) ∷ᵥ
      (positive 6 ∷ᵥ negative 7 ∷ᵥ negative 4 ∷ᵥ positive 5 ∷ᵥ
       positive 2 ∷ᵥ negative 3 ∷ᵥ positive 0 ∷ᵥ positive 1 ∷ᵥ []ᵥ) ∷ᵥ
      (positive 7 ∷ᵥ positive 6 ∷ᵥ negative 5 ∷ᵥ negative 4 ∷ᵥ
       positive 3 ∷ᵥ positive 2 ∷ᵥ negative 1 ∷ᵥ positive 0 ∷ᵥ []ᵥ) ∷ᵥ
      []ᵥ

    matrix-entry : F.Fin 8 → F.Fin 8 → Signed ℕ
    matrix-entry i j = V.lookup j (V.lookup i matrix-table)

    left-matrix : Vector8 → G.Mat 8 8
    left-matrix x i j = C.signed-value (coordinateN x) (matrix-entry i j)

    open C using (Bilinear; prod; neg; _⊕_)

    -- This compact table is checked against the unchanged multiplication
    -- coordinates by multiply-expression below.
    row-expression : F.Fin 8 → Bilinear (F.Fin 8) (F.Fin 8)
    row-expression f0 =
      prod f0 f0 ⊕ neg (prod f1 f1) ⊕ neg (prod f2 f2) ⊕ neg (prod f3 f3) ⊕
      neg (prod f4 f4) ⊕ neg (prod f5 f5) ⊕ neg (prod f6 f6) ⊕ neg (prod f7 f7)
    row-expression f1 =
      prod f0 f1 ⊕ prod f1 f0 ⊕ prod f2 f3 ⊕ neg (prod f3 f2) ⊕
      prod f4 f5 ⊕ neg (prod f5 f4) ⊕ neg (prod f6 f7) ⊕ prod f7 f6
    row-expression f2 =
      prod f0 f2 ⊕ neg (prod f1 f3) ⊕ prod f2 f0 ⊕ prod f3 f1 ⊕
      prod f4 f6 ⊕ prod f5 f7 ⊕ neg (prod f6 f4) ⊕ neg (prod f7 f5)
    row-expression f3 =
      prod f0 f3 ⊕ prod f1 f2 ⊕ neg (prod f2 f1) ⊕ prod f3 f0 ⊕
      prod f4 f7 ⊕ neg (prod f5 f6) ⊕ prod f6 f5 ⊕ neg (prod f7 f4)
    row-expression f4 =
      prod f0 f4 ⊕ neg (prod f1 f5) ⊕ neg (prod f2 f6) ⊕ neg (prod f3 f7) ⊕
      prod f4 f0 ⊕ prod f5 f1 ⊕ prod f6 f2 ⊕ prod f7 f3
    row-expression f5 =
      prod f0 f5 ⊕ prod f1 f4 ⊕ neg (prod f2 f7) ⊕ prod f3 f6 ⊕
      neg (prod f4 f1) ⊕ prod f5 f0 ⊕ neg (prod f6 f3) ⊕ prod f7 f2
    row-expression f6 =
      prod f0 f6 ⊕ prod f1 f7 ⊕ prod f2 f4 ⊕ neg (prod f3 f5) ⊕
      neg (prod f4 f2) ⊕ prod f5 f3 ⊕ prod f6 f0 ⊕ neg (prod f7 f1)
    row-expression f7 =
      prod f0 f7 ⊕ neg (prod f1 f6) ⊕ prod f2 f5 ⊕ prod f3 f4 ⊕
      neg (prod f4 f3) ⊕ neg (prod f5 f2) ⊕ prod f6 f1 ⊕ prod f7 f0

    multiply-expression : (x y : Vector8) (i : F.Fin 8) →
      coordinates (multiply x y) i ≡ C.evaluate (row-expression i) (coordinates x) (coordinates y)
    multiply-expression x y f0 = refl
    multiply-expression x y f1 = refl
    multiply-expression x y f2 = refl
    multiply-expression x y f3 = refl
    multiply-expression x y f4 = refl
    multiply-expression x y f5 = refl
    multiply-expression x y f6 = refl
    multiply-expression x y f7 = refl

    norm-coordinates : (x : Vector8) → norm x ≡ G.quadratic (coordinates x)
    norm-coordinates (vec8 x0 x1 x2 x3 x4 x5 x6 x7) = C.flatten8
      (x0 · x0) (x1 · x1) (x2 · x2) (x3 · x3)
      (x4 · x4) (x5 · x5) (x6 · x6) (x7 · x7)

    gram-terms : F.Fin 8 → F.Fin 8 → List (Signed C.Monomial)
    gram-terms i j = F.foldrFin _∷_ [] λ k →
      C.multiplySigned (matrix-entry k i) (matrix-entry k j)

    gram-normal : F.Fin 8 → F.Fin 8 → List (Signed C.Monomial)
    gram-normal i j = C.normalise-monomials (gram-terms i j)

    squares : List (Signed C.Monomial)
    squares = positive (0 , 0) ∷ positive (1 , 1) ∷ positive (2 , 2) ∷ positive (3 , 3) ∷
      positive (4 , 4) ∷ positive (5 , 5) ∷ positive (6 , 6) ∷ positive (7 , 7) ∷ []

    gram-target : F.Fin 8 → F.Fin 8 → List (Signed C.Monomial)
    gram-target i j = if i F.== j then squares else []

    tabulate : {A : Type₀} → (F.Fin 8 → F.Fin 8 → A) → Vec (Vec A 8) 8
    tabulate f = VP.FinVec→Vec λ i → VP.FinVec→Vec (f i)

    tabulate-readback : {A : Type₀} (f : F.Fin 8 → F.Fin 8 → A) (i j : F.Fin 8) →
      V.lookup j (V.lookup i (tabulate f)) ≡ f i j
    tabulate-readback f i j =
      cong (V.lookup j) (cong (λ r → r i)
        (VP.FinVec→Vec→FinVec (λ i → VP.FinVec→Vec (f i)))) ∙
      cong (λ r → r j) (VP.FinVec→Vec→FinVec (f i))

    abstract
      -- One kernel computation checks all 64 entries of the finite table.
      gram-data : tabulate gram-normal ≡ tabulate gram-target
      gram-data = refl

    abstract
      gram-certificate : (i j : F.Fin 8) → gram-normal i j ≡ gram-target i j
      gram-certificate i j = sym (tabulate-readback gram-normal i j) ∙
        cong (λ t → V.lookup j (V.lookup i t)) gram-data ∙ tabulate-readback gram-target i j

    gram-expanded : (x : Vector8) (i j : F.Fin 8) →
      G._⋆_ (G.transpose (left-matrix x)) (left-matrix x) i j ≡
      C.sumMap (C.signed-value (C.monomial-value (coordinateN x))) (gram-terms i j)
    gram-expanded x i j = S.∑Ext λ k →
      C.multiplySigned-sound (coordinateN x) (matrix-entry k i) (matrix-entry k j)

    gram-target-value : (x : Vector8) (i j : F.Fin 8) →
      C.sumMap (C.signed-value (C.monomial-value (coordinateN x))) (gram-target i j) ≡
      G.scalar-identity (norm x) i j
    gram-target-value x i j with i F.== j
    ... | true = sym (norm-coordinates x) ∙ sym (·IdR (norm x))
    ... | false = sym (T.0RightAnnihilates (norm x))

    abstract
      gram-entry : (x : Vector8) (i j : F.Fin 8) →
        G._⋆_ (G.transpose (left-matrix x)) (left-matrix x) i j ≡
        G.scalar-identity (norm x) i j
      gram-entry x i j = gram-expanded x i j ∙
        C.normalise-monomials-sound (coordinateN x) (gram-terms i j) ∙
        cong (C.sumMap (C.signed-value (C.monomial-value (coordinateN x)))) (gram-certificate i j) ∙
        gram-target-value x i j

    gram : (x : Vector8) → G._⋆_ (G.transpose (left-matrix x)) (left-matrix x) ≡
      G.scalar-identity (norm x)
    gram x = funExt (λ i → funExt (gram-entry x i))

    -- The same checked normalizer compares the original row syntax with
    -- the matrix action. No expanded coordinate-by-coordinate scalar paths.
    indexed-row : F.Fin 8 → C.Additive C.Monomial
    indexed-row i = C.substitute (λ p → C.atom (F.toℕ (fst p) , F.toℕ (snd p))) (row-expression i)

    row-terms : F.Fin 8 → List (Signed C.Monomial)
    row-terms i = C.flatten (indexed-row i)

    matrix-row-terms : F.Fin 8 → List (Signed C.Monomial)
    matrix-row-terms i = F.foldrFin _∷_ [] λ j →
      C.mapSigned (λ a → a , F.toℕ j) (matrix-entry i j)

    row-normal matrix-row-normal : F.Fin 8 → List (Signed C.Monomial)
    row-normal i = C.normalise-monomials (row-terms i)
    matrix-row-normal i = C.normalise-monomials (matrix-row-terms i)

    abstract
      row-data : VP.FinVec→Vec row-normal ≡ VP.FinVec→Vec matrix-row-normal
      row-data = refl

    abstract
      row-certificate : (i : F.Fin 8) → row-normal i ≡ matrix-row-normal i
      row-certificate i = sym (cong (λ r → r i) (VP.FinVec→Vec→FinVec row-normal)) ∙
        cong (V.lookup i) row-data ∙ cong (λ r → r i) (VP.FinVec→Vec→FinVec matrix-row-normal)

    row-value : Vector8 → Vector8 → C.Monomial → fst R
    row-value x y (a , b) = coordinateN x a · coordinateN y b

    matrix-term-value : (x y : Vector8) (i j : F.Fin 8) →
      left-matrix x i j · coordinates y j ≡
      C.signed-value (row-value x y) (C.mapSigned (λ a → a , F.toℕ j) (matrix-entry i j))
    matrix-term-value x y i j with matrix-entry i j
    ... | positive a = refl
    ... | negative a = T.-DistL· (coordinateN x a) (coordinates y j)

    matrix-row-expanded : (x y : Vector8) (i : F.Fin 8) →
      G.action (left-matrix x) (coordinates y) i ≡
      C.sumMap (C.signed-value (row-value x y)) (matrix-row-terms i)
    matrix-row-expanded x y i = S.∑Ext (matrix-term-value x y i)

    multiply-row-expanded : (x y : Vector8) (i : F.Fin 8) →
      coordinates (multiply x y) i ≡ C.sumMap (C.signed-value (row-value x y)) (row-terms i)
    multiply-row-expanded x y i = multiply-expression x y i ∙
      C.substitute-sound (λ p → C.atom (F.toℕ (fst p) , F.toℕ (snd p)))
        (row-expression i) (row-value x y) ∙ C.flatten-sound (indexed-row i) (row-value x y)

    abstract
      multiply-coordinate : (x y : Vector8) (i : F.Fin 8) →
        coordinates (multiply x y) i ≡ G.action (left-matrix x) (coordinates y) i
      multiply-coordinate x y i = multiply-row-expanded x y i ∙
        C.normalise-sound (row-value x y) (row-terms i) ∙
        cong (C.sumMap (C.signed-value (row-value x y))) (row-certificate i) ∙
        sym (C.normalise-sound (row-value x y) (matrix-row-terms i)) ∙
        sym (matrix-row-expanded x y i)

    multiply-coordinates : (x y : Vector8) →
      coordinates (multiply x y) ≡ G.action (left-matrix x) (coordinates y)
    multiply-coordinates x y = funExt (multiply-coordinate x y)

    norm-via-gram : (x y : Vector8) → norm (multiply x y) ≡ norm x · norm y
    norm-via-gram x y = norm-coordinates (multiply x y) ∙
      cong G.quadratic (multiply-coordinates x y) ∙
      G.gram-norm (left-matrix x) (norm x) (gram x) (coordinates y) ∙
      cong (norm x ·_) (sym (norm-coordinates y))

  norm-multiplicative : (x y : Vector8) →
    norm (multiply x y) ≡ norm x · norm y
  norm-multiplicative = norm-via-gram


  private

    coordinates-path : {x y : Vector8} →
      ((i : F.Fin 8) → coordinates x i ≡ coordinates y i) → x ≡ y
    coordinates-path p = vector-path (p f0) (p f1) (p f2) (p f3) (p f4) (p f5) (p f6) (p f7)

    coordinates-add : (x y : Vector8) (i : F.Fin 8) →
      coordinates (add-vector x y) i ≡ coordinates x i + coordinates y i
    coordinates-add x y f0 = refl
    coordinates-add x y f1 = refl
    coordinates-add x y f2 = refl
    coordinates-add x y f3 = refl
    coordinates-add x y f4 = refl
    coordinates-add x y f5 = refl
    coordinates-add x y f6 = refl
    coordinates-add x y f7 = refl

    -- Each unit certificate computes to one coordinate atom after the
    -- generic, proved elimination of zero summands.
    basis-zero : F.Fin 8 → Bool
    basis-zero f0 = true
    basis-zero (F.suc i) = false

    coordinates-unit : (i : F.Fin 8) →
      coordinates unit-vector i ≡ C.indicator basis-zero i
    coordinates-unit f0 = refl
    coordinates-unit f1 = refl
    coordinates-unit f2 = refl
    coordinates-unit f3 = refl
    coordinates-unit f4 = refl
    coordinates-unit f5 = refl
    coordinates-unit f6 = refl
    coordinates-unit f7 = refl

    left-unit-expression : (i : F.Fin 8) →
      C.substitute (C.select-left basis-zero) (row-expression i) ≡ C.atom i
    left-unit-expression f0 = refl
    left-unit-expression f1 = refl
    left-unit-expression f2 = refl
    left-unit-expression f3 = refl
    left-unit-expression f4 = refl
    left-unit-expression f5 = refl
    left-unit-expression f6 = refl
    left-unit-expression f7 = refl

    right-unit-expression : (i : F.Fin 8) →
      C.substitute (C.select-right basis-zero) (row-expression i) ≡ C.atom i
    right-unit-expression f0 = refl
    right-unit-expression f1 = refl
    right-unit-expression f2 = refl
    right-unit-expression f3 = refl
    right-unit-expression f4 = refl
    right-unit-expression f5 = refl
    right-unit-expression f6 = refl
    right-unit-expression f7 = refl

  multiply-unit-left : (x : Vector8) → multiply unit-vector x ≡ x
  multiply-unit-left x = coordinates-path λ i →
    multiply-expression unit-vector x i ∙
    cong (λ u → C.evaluate (row-expression i) u (coordinates x)) (funExt coordinates-unit) ∙
    C.evaluate-unit-left (row-expression i) basis-zero (coordinates x) ∙
    cong (λ e → C.interpret e (coordinates x)) (left-unit-expression i)

  multiply-unit-right : (x : Vector8) → multiply x unit-vector ≡ x
  multiply-unit-right x = coordinates-path λ i →
    multiply-expression x unit-vector i ∙
    cong (C.evaluate (row-expression i) (coordinates x)) (funExt coordinates-unit) ∙
    C.evaluate-unit-right (row-expression i) basis-zero (coordinates x) ∙
    cong (λ e → C.interpret e (coordinates x)) (right-unit-expression i)

  multiply-add-left : (x y z : Vector8) →
    multiply (add-vector x y) z ≡ add-vector (multiply x z) (multiply y z)
  multiply-add-left x y z = coordinates-path λ i →
    multiply-expression (add-vector x y) z i ∙
    cong (λ u → C.evaluate (row-expression i) u (coordinates z))
      (funExt (coordinates-add x y)) ∙
    C.evaluate-add-left (row-expression i) (coordinates x) (coordinates y) (coordinates z) ∙
    cong₂ _+_ (sym (multiply-expression x z i)) (sym (multiply-expression y z i)) ∙
    sym (coordinates-add (multiply x z) (multiply y z) i)

  multiply-add-right : (x y z : Vector8) →
    multiply x (add-vector y z) ≡ add-vector (multiply x y) (multiply x z)
  multiply-add-right x y z = coordinates-path λ i →
    multiply-expression x (add-vector y z) i ∙
    cong (C.evaluate (row-expression i) (coordinates x)) (funExt (coordinates-add y z)) ∙
    C.evaluate-add-right (row-expression i) (coordinates x) (coordinates y) (coordinates z) ∙
    cong₂ _+_ (sym (multiply-expression x y i)) (sym (multiply-expression x z i)) ∙
    sym (coordinates-add (multiply x y) (multiply x z) i)


-- Specialize all operations and proved identities to the actual integers.
module IntegerOctonions = Orthogonal8 ℤCommRing
