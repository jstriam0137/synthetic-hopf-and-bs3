{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveDyadicCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (¬_; yes; no; Dec)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
open import HopfInvariantOne.Algebra.MilnorCoassociativity using (twoPower-agrees)
open import HopfInvariantOne.Algebra.DyadicSmallSums using (power-injective)
import HopfInvariantOne.Geometry.ProjectivePowerCoordinates as P
import HopfInvariantOne.Geometry.ProjectivePowerExponents as E
import HopfInvariantOne.Geometry.ProjectiveVectorProducts as V
import HopfInvariantOne.Geometry.ProjectiveLabeledVector as Vector
import HopfInvariantOne.Geometry.ProjectiveDyadicExpansion as D
import HopfInvariantOne.Geometry.EMGradedReadDegree as Focus
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tagged

private
  powers : ∀ i j → twoPower i ≡ twoPower j → i ≡ j
  powers i j e = power-injective i j (sym (twoPower-agrees i) ∙ e ∙ twoPower-agrees j)
  inject : (r : ℕ) (a b : Vec ℕ (suc r)) → V.exponents r a ≡ V.exponents r b → a ≡ b
  inject zero (i ∷ []) (j ∷ []) e = cong (_∷ []) (powers i j e)
  inject (suc r) (i ∷ a) (j ∷ b) e = cong₂ _∷_ (powers i j (cong snd e)) (inject r a b (cong fst e))

module At (r : ℕ) (target : Vec ℕ (suc r)) where
  X = P.Product r
  module M = V.On.A X
  v = V.exponents r target
  t = E.weight r v
  i = E.label r t v refl
  module F = Focus.At X Scalars t (P.observe r t i)
  ρ = F.graded
  module R = Tagged.Tag.Read X Scalars using (read)
  read : Vec ℕ (suc r) → Cubical.Data.Bool.Bool
  read xs = M.read ρ (D.decode (Vector.monomial (V.axes r) xs))
  same : read target ≡ true
  same = cong (R.read ρ) (V.represents r target ∙ V.named r t v refl) ∙ F.matches (P.basis r t i) ∙ P.self r t i
  other : (xs : Vec ℕ (suc r)) → ¬ (xs ≡ target) → read xs ≡ false
  other xs ne = cong (R.read ρ) (V.represents r xs) ∙ cases (discreteℕ h t)
    where
    u = V.exponents r xs
    h = E.weight r u
    cases : Dec (h ≡ t) → R.read ρ (V.product r u) ≡ false
    cases (no neq) = cong (R.read ρ) (V.named r h u refl) ∙ F.elsewhere h neq _
    cases (yes e) = cong (R.read ρ) (V.named r t u e) ∙ F.matches (P.basis r t j) ∙ P.different r t i j
      (λ eq → ne (inject r xs target (sym (E.reads r t u e) ∙ cong (E.axes r t) eq ∙ E.reads r t v refl)))
      where j = E.label r t u e
