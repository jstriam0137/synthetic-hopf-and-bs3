{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; ∙Π; ∙Π∘∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMLifting as L
import HopfInvariantOne.Geometry.FiniteEMOffDegreeLift as Off
import HopfInvariantOne.Geometry.FiniteEMDoubleLift as Doub
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

module At {X : Pointed₀} {L′ : EM.EMCoordinates} (obs : EM.Observations X L′) (n : ℕ) where
  private
    module R = Rep.At {ℓ = ℓ-zero} n using (cl; factor)
    module H = AbGroupStr (πAb n X .snd)
    sphere-id = idfun∙ (S₊∙ (2 + n))
    double = Spherical.Initial.twice n
  off : (v : S₊∙ (2 + n) →∙ X) → ((j : Fin (EM.EMCoordinates.count L′)) → ¬ (EM.EMCoordinates.degree L′ j ≡ 2 + n))
    → PT.∥ L.Coordinates.LiftData obs v ∥₁
  off v distinct = R.factor (EM.Stage.projection obs) v (Off.At.lift obs n distinct (R.cl v))
  abstract
    double-class : (v : S₊∙ (2 + n) →∙ X) → R.cl (v ∘∙ double) ≡ R.cl v H.+ R.cl v
    double-class v = cong R.cl (∙Π∘∙ (suc n) sphere-id sphere-id v ∙ cong₂ ∙Π (∘∙-idˡ v) (∘∙-idˡ v))
      ∙ IsGroupHom.pres· (π'Gr≅πGr (suc n) X .snd) ST.∣ v ∣₂ ST.∣ v ∣₂
    doubled : (v : S₊∙ (2 + n) →∙ X) → PT.∥ L.Coordinates.LiftData obs (v ∘∙ double) ∥₁
    doubled v = R.factor (EM.Stage.projection obs) (v ∘∙ double)
      (PT.map (λ { (x , e) → x , e ∙ sym (double-class v) }) (Doub.At.double-lift obs n (R.cl v)))
