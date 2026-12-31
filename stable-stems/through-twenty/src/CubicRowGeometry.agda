{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicRowGeometry where

-- The join row with scalar in the seventh stem, normalized to
-- the usual α and degree-three maps in the two horizontal rows.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Susp using (suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (-Π; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspensionComposition using (S; iterate; module Along)
open import ThirdStageRaise using (step)
open import BetaOne as B using (α₁)
open import TodaRowTest using (module AtRows)
open import TodaRow using (Row)
import SphereJoinRow
import TodaSuspension
import BetaFive
open ST using (∣_∣₂)

d = degree 15 3
f = α₁ 11
g = α₁ 14
e = degree 21 3
h = degree 22 3
k = α₁ 18
q = α₁ 21
p = degree 28 3

private
  u = degree 5 3
  a = α₁ 1
  b = α₁ 4
  v = degree 11 3

abstract
  raised : (m n : ℕ) → ∣ Along.ordinary m m n (degree m 3) ∣₂ ≡ ∣ degree (n + m) 3 ∣₂
  raised m zero = refl
  raised m (suc n) = cong (ST.map λ x → suspFun∙ (fst x)) (raised m n)
    ∙ ordinary-degree-class (n + m) 3

  -- Keep the iterates on homotopy classes. Expanding the composite
  -- of twenty-one suspension maps dominates the cost of the mirror square.
  alpha : (j : ℕ) → fst (fst (Stem.stabilize 3 j)) ∣ α₁ 0 ∣₂ ≡ ∣ α₁ j ∣₂
  alpha zero = refl
  alpha (suc j) = cong (fst (fst (Stem.step 3 j))) (alpha j) ∙ B.step j

  free : {A B : Pointed₀} {l r : A →∙ B} → ∣ l ∣₂ ≡ ∣ r ∣₂ → T.∥ fst l ≡ fst r ∥₁
  free w = T.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso w)

private
  abstract
    ua : T.∥ u ∘∙ a ≡ const∙ _ _ ∥₁
    ua = Iso.fun ST.PathIdTrunc₀Iso (cong (fst (π'∘∙Hom 8 u)) (sym (B.step 0))
      ∙ target-degree (α₁ 0) 3 ∙ cong (pos 3 ℤ[ π'Gr 8 (S 5) ]·_) (B.step 0) ∙ B.three 1)

    ab : T.∥ a ∘∙ b ≡ const∙ _ _ ∥₁
    ab = T.rec T.squash₁ (λ { (x , m) → T.map (λ h → fst (fst h))
      (TodaSuspension.Between.member-at (α₁ 0) (α₁ 3) (α₁ 6) a b (α₁ 7) (step 0) (step 3) (step 6)
        x m) }) BetaFive.exists

    bv : T.∥ b ∘∙ v ≡ const∙ _ _ ∥₁
    bv = Iso.fun ST.PathIdTrunc₀Iso (source-degree 11 3 b ∙ B.three 4)

    F : T.∥ fst (Along.ordinary 8 5 10 a) ≡ fst f ∥₁
    F = free (sym (Along.computes 8 5 10 a) ∙ sym (cong (fst (iterate 8 5 10)) (alpha 1)) ∙ alpha 11)
    G : T.∥ fst (Along.ordinary 11 8 10 b) ≡ fst g ∥₁
    G = free (sym (Along.computes 11 8 10 b) ∙ sym (cong (fst (iterate 11 8 10)) (alpha 4)) ∙ alpha 14)
    K : T.∥ fst (Along.ordinary 8 5 17 a) ≡ fst k ∥₁
    K = free (sym (Along.computes 8 5 17 a) ∙ sym (cong (fst (iterate 8 5 17)) (alpha 1)) ∙ alpha 18)
    Q : T.∥ fst (Along.ordinary 11 8 17 b) ≡ fst q ∥₁
    Q = free (sym (Along.computes 11 8 17 b) ∙ sym (cong (fst (iterate 11 8 17)) (alpha 4)) ∙ alpha 21)

Scalar = S 15 →∙ S 8

module For (s : Scalar) where
  module A = SphereJoinRow.Cubic s
  U = A.A.positive
  V = A.B.opposite
  W = A.C.positive
  L = -Π U
  R = -Π W
  module Test = AtRows d f g e h k q p L U V W R

  abstract
    combine : (t : u ∘∙ a ≡ const∙ _ _) (j : a ∘∙ b ≡ const∙ _ _) (l : b ∘∙ v ≡ const∙ _ _) →
      fst (Along.ordinary 5 5 10 u) ≡ fst d → fst (Along.ordinary 8 5 10 a) ≡ fst f →
      fst (Along.ordinary 11 8 10 b) ≡ fst g → fst (Along.ordinary 11 11 10 v) ≡ fst e →
      fst (Along.ordinary 5 5 17 u) ≡ fst h → fst (Along.ordinary 8 5 17 a) ≡ fst k →
      fst (Along.ordinary 11 8 17 b) ≡ fst q → fst (Along.ordinary 11 11 17 v) ≡ fst p →
      Test.Rows U W
    combine t j l D F₁ G₁ E H K₁ Q₁ P = transport (λ i →
      Row (D i) (F₁ i) (G₁ i) (E i) (H i) (K₁ i) (Q₁ i) (P i) (fst U) (fst U) (fst V) (fst W) (fst W))
        (A.At.obtain u a b v (λ z i → fst (t i) z) (λ z i → fst (j i) z) (λ z i → fst (l i) z))

    actual : T.∥ Test.Rows U W ∥₁
    actual = T.rec3 T.squash₁ (λ t j l →
      T.rec3 T.squash₁ (λ D F₁ G₁ →
      T.rec3 T.squash₁ (λ E H K₁ →
      T.map2 (combine t j l D F₁ G₁ E H K₁)
        Q (free (raised 11 17)))
        (free (raised 11 10)) (free (raised 5 17)) K)
        (free (raised 5 10)) F G)
        ua ab bv
