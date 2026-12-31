{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthHalf where

-- A four-torsion stable class already comes from S⁶. Its double
-- is κν², independently of both Toda tracks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableStems.Vanishing using (fourth-stem)
open import ThreeByThree using (Period)
open import DyadicScale using (doubles)
open import KernelLabels using (widen)
open import DyadicPowers using (module Op)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentySixthEntry using (x; on-representative)
open import TwentySixthProduct using (right)
open import TwentySixthRise using (up; module At)
open import TwentySixthExact using (A₆; c₆; finite)
import FiniteBinaryProjection
import TwentyHalfReverse
open ST using (∣_∣₂)

Double : fst A₆ → Type₀
Double v = Op.twice X (fst up v) ≡ κν²
AtFour : fst A₆ → Type₀
AtFour v = Period 32 A₆ v × (¬ Period 2 X (fst up v))
Exponent = (r : ℕ) (u : fst A₆) → Period (2 ^ r) A₆ u → Period 32 A₆ u

module For (g : S₊∙ 18 →∙ S₊∙ 3) (e : ∣ g ∣₂ ≡ x) where
  open At g using (module B; member)
  abstract
    candidates : T.∥ B.Candidate ∥₁
    candidates = B.from-null-classes (isContr→isProp (fourth-stem 0) _ _) (right g e)

    double : (v : fst A₆) → B.Member v → Double v
    double v m = TwentyHalfReverse.At.double g (on-representative g e) (fst up v) (member v m)

    value : T.∥ Σ[ v ∈ fst A₆ ] Double v ∥₁
    value = T.map (λ { (v , t) → v , double v t }) candidates

abstract
  value : T.∥ Σ[ v ∈ fst A₆ ] Double v ∥₁
  value = ST.elim {B = λ y → y ≡ x → T.∥ Σ[ v ∈ fst A₆ ] Double v ∥₁}
    (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _))) For.value x refl

  long : (v : fst A₆) → Double v → ¬ Period 2 X (fst up v)
  long v t q = nonzero (sym t ∙ doubles X 1 (fst up v) ∙ q)

  order : (v : fst A₆) → Double v → Period 4 X (fst up v)
  order v t = sym (doubles X 2 (fst up v)) ∙ cong (Op.twice X) t ∙ period

module Given (exponent : Exponent) where
  module P = FiniteBinaryProjection.At c₆ 5 exponent finite
  abstract
    same : (v : fst A₆) → Double v → fst up (P.project v) ≡ fst up v
    same v t = P.preserves up v (widen X 2 5 (3 , refl) _ (order v t))

    doubles-to : (v : fst A₆) → Double v → Double (P.project v)
    doubles-to v t = cong (Op.twice X) (same v t) ∙ t

    exists : T.∥ Σ[ v ∈ fst A₆ ] AtFour v ∥₁
    exists = T.map (λ { (v , t) → P.project v , P.order v , long _ (doubles-to v t) }) value
