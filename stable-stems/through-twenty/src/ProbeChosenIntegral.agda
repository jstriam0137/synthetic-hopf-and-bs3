{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeChosenIntegral where

-- A pointed integral representative of x, given by the explicit
-- projective monomial and a Bockstein of Sq²r.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)

private module PointwiseBocksteinFifty where
  -- Fix the comparison of the integral Bockstein and Sq¹ by
  -- restriction along the universal integral reduction.
  open import Cubical.Foundations.Isomorphism using (Iso)
  import Cubical.HITs.SetTruncation as ST
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import AdamsTerms using (H; module At)
  open import SuspendedProjectiveClass using (K)
  open import SteenrodOnClasses using (first-word)
  import CoefficientPullback
  import PointwiseFibreReduction
  import PointwiseReduction
  import BinaryEqualityChoice
  import SphereReductionDomain
  import IntegralFirstSquare
  open ST using (∣_∣₂)

  module I = SphereReductionDomain.At 50
  private module J = SphereReductionDomain.At 49 using (s)
  module E = IntegralFirstSquare.Degree 48
  private
    module A = At (K 50) using (module R)
    module B = BinaryEqualityChoice.Along 50 J.s (CoefficientPullback.At.equivalence 48) using (choose)
    ι : fst (H (K 50) 50)
    ι = ∣ idfun∙ (K 50) ∣₂
    abstract
      reads : ∣ I.s ∘∙ E.β ∣₂ ≡ ∣ Sq⁺∙ 50 1 ∣₂
      reads = E.reads ∙ A.R.faithful 51 _ _
        (first-word {X = K 50} {n = 50} ι ∙ sym (A.R.square 50 1 ι))
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl)

      restrict : (I.s ∘∙ E.β) ∘∙ J.s ≡ Sq⁺∙ 50 1 ∘∙ J.s
      restrict = ∘∙-assoc I.s E.β J.s
        ∙ cong (I.s ∘∙_) (PointwiseFibreReduction.At.null 48)
        ∙ constantPointed≡ _ (funExt λ _ → snd I.s)
        ∙ sym (PointwiseReduction.At.reduction 49)

  abstract
    comparison : I.s ∘∙ E.β ≡ Sq⁺∙ 50 1
    comparison = B.choose _ _ (Iso.fun ST.PathIdTrunc₀Iso reads) restrict

private module ProbeIntegralMonomial where
  -- The integral monomial A³B lifts the chosen representative
  -- itself, including the 43 iterated suspension maps.

  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; isSetℕ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
  open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-assoc)
  open import TowerProbeBase using (B; P; module I; u; a; formula; module Suspension)
  import ReductionCupTwo
  import SphereReductionDomain
  import ProbeSuspensionTracks
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
  import IntegralSuspensionTrack
  private
    module A (n : ℕ) = SphereReductionDomain.At (suc n)
    module J = SphereReductionDomain.At 7 using (Z; s)
    module L = SphereReductionDomain.At 50 using (Z; s)
    x y : B →∙ I.Z
    x = fst , refl
    y = snd , refl

    times : (n : ℕ) → (B →∙ A.Z n) → B →∙ A.Z (2 + n)
    times n f = (λ z → fst x z ⌣ₖ fst f z) ,
      (cong (fst x (pt B) ⌣ₖ_) (snd f) ∙ ⌣ₖ-0ₖ 2 (2 + n) _)

    z : B →∙ J.Z
    z = times 4 (times 2 (times 0 y))

    abstract
      combine : (m n : ℕ) (u : EM ℤ/2 2) (v : EM ℤ/2 m) (w : EM ℤ/2 n) →
        mul 2 (m + n) u (mul m n v w) ≡ mul (2 + m) n (mul 2 m u v) w
      combine m n u v w = subst (λ (q : 2 + (m + n) ≡ 2 + (m + n)) → PathP (λ i →
          EM ℤ/2 (q i)) (mul 2 (m + n) u (mul m n v w)) (mul (2 + m) n (mul 2 m u v) w))
        (isSetℕ _ _ (Cubical.Data.Nat.+-assoc 2 m n) refl)
        (mul-assoc 2 m n u v w)

      bottom : J.s ∘∙ z ≡ u
      bottom = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 8)
        (funExt λ { (a , b) → ReductionCupTwo.At.reads 4 a (a ⌣ₖ (a ⌣ₖ b))
          ∙ cong (mul 2 6 (fst I.s a))
            (ReductionCupTwo.At.reads 2 a (a ⌣ₖ b)
             ∙ cong (mul 2 4 (fst I.s a)) (ReductionCupTwo.At.reads 0 a b)
             ∙ combine 2 2 (fst I.s a) (fst I.s a) (fst I.s b))
          ∙ combine 4 2 (fst I.s a) (mul 2 2 (fst I.s a) (fst I.s a)) (fst I.s b) })

    module S = IntegralSuspensionTrack.From B 8 (6 , refl) z using (agrees; raise)

    abstract
      shift : (k : ℕ) → ProbeSuspensionTracks.At.w B 8 (J.s ∘∙ z) k ≡ Suspension.w k
      shift zero = bottom
      shift (suc k) = cong (cup-suspend (k + 8)) (shift k)

  abstract
    monomial : P →∙ L.Z
    monomial = S.raise 43

    reduces : L.s ∘∙ monomial ≡ a
    reduces = S.agrees 43 ∙ shift 43 ∙ sym formula

open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdemNormalForm using (adem)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import PointwiseAdem using (add; E)
open import TowerProbe using (G; x; r; p)
open import ProbeCalibratedSpace using (Integral)
open import ProbeJointInput using (d; module L)
open import TowerProbeComparison using (g)
import ProbeSuspendedReal as A
module M = ProbeIntegralMonomial
module T = PointwiseBocksteinFifty
import IntegralModTwoSum
private
  module S = IntegralModTwoSum.At 50 using (reduction-add; sum)
  left right : G →∙ L.Z
  left = M.monomial ∘∙ p
  right = T.E.β ∘∙ (Sq⁺∙ 48 2 ∘∙ r)

  abstract
    first-two : (u : E 48) → Sq⁺ 50 1 (Sq⁺ 48 2 u) ≡ Sq⁺ 48 3 u
    first-two = adem 48 1 2 tt

map : G →∙ L.Z
map = S.sum left right

abstract
  reduces : L.s ∘∙ map ≡ x
  reduces = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51)
    (funExt λ y → S.reduction-add (fst left y) (fst right y)
      ∙ cong₂ (add 51) (λ i → fst (M.reduces i) (fst p y))
        ((λ i → fst (T.comparison i) (Sq⁺ 48 2 (fst r y))) ∙ first-two (fst r y)))

  at-zero : (y : typ A.T) → fst map (fst (g ∘∙ d) y) ≡ pt L.Z
  at-zero y = snd map

chosen : Integral
chosen = map , cong ∣_∣₂ reduces
