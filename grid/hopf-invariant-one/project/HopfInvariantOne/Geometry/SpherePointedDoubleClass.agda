{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SpherePointedDoubleClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; ∙Π; ∙Π∘∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphericalInitialLifts as S
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as R
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

module At (n : ℕ) (X : Pointed₀) where
  private
    module G = AbGroupStr (πAb n X .snd)
    cl : (S₊∙ (2 + n) →∙ X) → πAb n X .fst
    cl = R.At.cl n
    sphere-id = idfun∙ (S₊∙ (2 + n))
  abstract
    double : (v : S₊∙ (2 + n) →∙ X) → cl (v ∘∙ S.Initial.twice n) ≡ G._+_ (cl v) (cl v)
    double v = cong cl (∙Π∘∙ (suc n) sphere-id sphere-id v ∙ cong₂ ∙Π (∘∙-idˡ v) (∘∙-idˡ v))
      ∙ IsGroupHom.pres· (π'Gr≅πGr (suc n) X .snd) ST.∣ v ∣₂ ST.∣ v ∣₂

    projected : {A B : Pointed₀} (p : A →∙ B) (q : B →∙ X)
      (z : S₊∙ (2 + n) →∙ A) (v : S₊∙ (2 + n) →∙ B) → p ∘∙ z ≡ v ∘∙ S.Initial.twice n
      → G._+_ (cl (q ∘∙ v)) (cl (q ∘∙ v)) ≡ G.0g → cl ((q ∘∙ p) ∘∙ z) ≡ G.0g
    projected p q z v h nil = cong cl (∘∙-assoc q p z ∙ cong (q ∘∙_) h ∙ sym (∘∙-assoc q v (S.Initial.twice n)))
      ∙ double (q ∘∙ v) ∙ nil
