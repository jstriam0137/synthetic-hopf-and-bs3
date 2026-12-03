{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdObservedLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17MooreReadout as Read
import HopfInvariantOne.Geometry.SpherePointedDoubleClass as Twice
import HopfInvariantOne.Geometry.SphericalInitialLifts as S
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lift
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

private
  j₁₆ : Fin 8
  j₁₆ = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
  twice = S.Initial.twice 72
  module H = AbGroupStr (πAb 72 (S₊∙ 60) .snd)

module At {X : Pointed₀} (π : X →∙ S₊∙ 60) (obs : EM.Observations X T.coordinates) where
  private
    module P = EM.Stage obs using (next; projection)
    module Q = Cof.PointedArrow P.projection using (quotient; Cofiber)
    module D = LES.Sequence P.projection ℤ/2 74 using (connecting)
    proj = π ∘∙ P.projection
  module On (u : S₊∙ 74 →∙ X) (g : T.E.Generators (Real.CohomologySquares Q.Cofiber))
    (w : coHomRed 74 ℤ/2 P.next)
    (bound : D.connecting .fst w ≡ T.E.evaluate (Real.CohomologySquares Q.Cofiber) g T.third)
    (second : ¬ (coHomFun∙ 74 u (coHomFun∙ 74 Q.quotient (g j₁₆)) ≡ 0ₕ∙ 74))
    (zero : H._+_ (Rep.At.cl 72 (π ∘∙ u)) (Rep.At.cl 72 (π ∘∙ u)) ≡ H.0g) where
    Factor = S₊∙ 74 →∙ P.next
    Over : Factor → Type₀
    Over v = P.projection ∘∙ v ≡ u ∘∙ twice
    Detected : Factor → Type₀
    Detected v = ¬ (coHomFun∙ 74 v w ≡ 0ₕ∙ 74)
    Zero : Factor → Type₀
    Zero v = Rep.At.cl 72 (proj ∘∙ v) ≡ H.0g
    Result : Type₀
    Result = Σ[ v ∈ Factor ] (Over v × (Detected v × Zero v))
    module Fields (x : Result) where
      factor = x .fst
      over = x .snd .fst
      detected = x .snd .snd .fst
      absolute-zero = x .snd .snd .snd
    private
      make : (v : Factor) → (p : Over v) → Result
      make v p = v , p , Read.At.detects P.projection v u (λ x i → p (~ i) .fst x) g w bound second ,
        Twice.At.projected 72 (S₊∙ 60) P.projection π v u p zero
    abstract
      exists : PT.∥ Result ∥₁
      exists = PT.map (λ { (v , p) → make v p }) (Lift.At.doubled {L′ = T.coordinates} obs 72 u)
