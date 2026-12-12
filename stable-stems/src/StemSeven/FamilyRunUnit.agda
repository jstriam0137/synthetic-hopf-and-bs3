{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FamilyRunUnit where

-- The canonical retraction of the suspension unit transports
-- loop multiplication to an actual unital operation on the sphere.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import StemSeven.Projection using (Projection; SphereFibre)
open import StemSeven.FamilyRunCore
import StemSeven.CanonicalChart as Chart

abstract
  multiply : (f : Projection) → SphereFibre f → Σ[ m ∈ Raw ] Unital m
  multiply f s = (λ x y → r (p x ∙ p y)) ,
    (λ x → cong r (cong (_∙ p x) (snd σ) ∙ sym (lUnit (p x))) ∙ retract x) ,
    (λ x → cong r (cong (p x ∙_) (snd σ) ∙ sym (rUnit (p x))) ∙ retract x)
    where
    σ : S₊∙ 7 →∙ Ω (S₊∙ 8)
    σ = toSuspPointed (S₊∙ 7)
    p : X → typ (Ω (S₊∙ 8))
    p = fst σ
    r : typ (Ω (S₊∙ 8)) → X
    r = fst (Chart.On.eval f s)
    retract : (x : X) → r (p x) ≡ x
    retract x = cong (λ u → fst u x) (Chart.On.eval-unit f s)

