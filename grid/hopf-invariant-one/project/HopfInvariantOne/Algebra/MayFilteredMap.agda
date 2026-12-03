{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayFilteredMap where

-- Binary-generator bounds suffice for an actual polynomial ring map
-- to preserve the genuine May filtration, in any two tensor arities.
-- The extension uses the exact binary factorization of monomials.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayBinaryFactorization as Factorization
import HopfInvariantOne.Algebra.PolynomialFilteredMap as FilteredMap

module Evaluation (arity : ℕ) where
  module F = Filtration.Construction arity
  module E = Exponentiation F.Ring
  open F.W.M using (Monomial; power)

  monomial-power : (m : Monomial) (n : ℕ)
    → F.P.monomial-value (power m n) ≡ F.P.monomial-value m E.^ n
  monomial-power m zero = refl
  monomial-power m (suc n) = cong (F.R._·_ (F.P.monomial-value m)) (monomial-power m n)

  monomial-frobenius : (m : Monomial) (k : ℕ)
    → F.P.monomial-value (power m (CF.twoPower k))
      ≡ CF.Powers.frobenius F.Ring k (F.P.monomial-value m)
  monomial-frobenius m k = monomial-power m (CF.twoPower k)
    ∙ sym (CF.Powers.frobenius-is-power F.Ring k (F.P.monomial-value m))

module Construction (sourceArity targetArity : ℕ)
  (f : CommRingHom (Filtration.Construction.Ring sourceArity) (Filtration.Construction.Ring targetArity)) where
  module Source = Filtration.Construction sourceArity
  module Target = Filtration.Construction targetArity
  module B = Factorization.Construction sourceArity
  open Source.W using (Variable; cost; weight)
  open Source.W.M using (Monomial; power)

  BinaryBound : Type₀
  BinaryBound = (v : Variable) (k : ℕ)
    → Target.Level.discard (cost v) .fst
        (f .fst (Source.P.monomial-value (power FCM.⟦ v ⟧ (CF.twoPower k))))
      ≡ Target.R.0r

  module FromBinary (binaryBound : BinaryBound) where
    binaryImage : (b : B.BinaryFactor) → Target.Filtered (cost (b .fst)) .fst
    binaryImage (v , k) = f .fst (Source.P.monomial-value (B.factorMonomial (v , k))) , binaryBound v k

    listImage : (bs : List B.BinaryFactor) → Target.Filtered (B.sumCosts bs) .fst
    listImage [] = Target.unit
    listImage (b ∷ bs) = Target.product (cost (b .fst)) (B.sumCosts bs) (binaryImage b) (listImage bs)

    listImage-underlying : (bs : List B.BinaryFactor)
      → listImage bs .fst ≡ f .fst (Source.P.monomial-value (B.productFactors bs))
    listImage-underlying [] = sym (IsCommRingHom.pres1 (f .snd))
    listImage-underlying (b ∷ bs) = cong (Target.R._·_ (binaryImage b .fst)) (listImage-underlying bs)
      ∙ sym (IsCommRingHom.pres· (f .snd) (Source.P.monomial-value (B.factorMonomial b))
          (Source.P.monomial-value (B.productFactors bs)))

    monomial-bound : (m : Monomial)
      → Target.Level.discard (weight m) .fst (f .fst (Source.P.monomial-value m)) ≡ Target.R.0r
    monomial-bound m = subst
      (λ p → Target.Level.discard p .fst (f .fst (Source.P.monomial-value m)) ≡ Target.R.0r)
      (B.weight-factorization m)
      (cong (Target.Level.discard (B.sumCosts (B.binaryFactors m)) .fst)
        (sym (listImage-underlying (B.binaryFactors m)
          ∙ cong (λ z → f .fst (Source.P.monomial-value z)) (B.binary-factorization m)))
        ∙ listImage (B.binaryFactors m) .snd)

    selected-bound : (p : ℕ) (m : Monomial) → Source.within p m ≡ true
      → Target.Level.discard p .fst (f .fst (Source.P.monomial-value m)) ≡ Target.R.0r
    selected-bound p m chosen =
      Target.enlarge (weight m) p (Source.within-sound p m chosen) .fst
        (f .fst (Source.P.monomial-value m) , monomial-bound m) .snd

    module MapAt (p : ℕ) = FilteredMap.Construction
      Source.W.Variable Target.W.Variable (Source.within p) (Target.within p) (CP.additiveHom f)
    module Restricted (p : ℕ) = MapAt.Restriction p (selected-bound p)

    restrict : (p : ℕ) → AbGroupHom (Source.Filtered p) (Target.Filtered p)
    restrict p = Restricted.restrict p

    underlying : (p : ℕ) (x : Source.Filtered p .fst)
      → restrict p .fst x .fst ≡ f .fst (x .fst)
    underlying p x = refl
