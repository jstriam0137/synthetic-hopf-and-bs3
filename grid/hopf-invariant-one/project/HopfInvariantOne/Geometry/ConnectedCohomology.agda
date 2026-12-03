{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ConnectedCohomology where

-- Connectivity gives an equivalence on the actual pointed EM mapping
-- types, and hence the actual pullback homomorphism on reduced cohomology.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRedGr; coHomHom∙; coHomFun∙)
import Cubical.HITs.SetTruncation as ST

private
  variable
    ℓ ℓ' : Level

module Pullback {A B : Pointed ℓ} (G : AbGroup ℓ') (d : ℕ)
  (f : A →∙ B) (connected : isConnectedFun (2 + d) (f .fst)) where

  private
    underlying : Iso (typ B → EM G d) (typ A → EM G d)
    underlying = elim.isIsoPrecompose (f .fst) (2 + d)
      (λ _ → EM G d , hLevelEM G d) connected

  pointed-mapping-iso : Iso (B →∙ EM∙ G d) (A →∙ EM∙ G d)
  Iso.fun pointed-mapping-iso g = g ∘∙ f
  Iso.inv pointed-mapping-iso h .fst = Iso.inv underlying (h .fst)
  Iso.inv pointed-mapping-iso h .snd =
    sym (cong (Iso.inv underlying (h .fst)) (f .snd))
    ∙ funExt⁻ (Iso.sec underlying (h .fst)) (pt A)
    ∙ h .snd
  Iso.sec pointed-mapping-iso h = →∙Homogeneous≡ (isHomogeneousEM d)
    (Iso.sec underlying (h .fst))
  Iso.ret pointed-mapping-iso g = →∙Homogeneous≡ (isHomogeneousEM d)
    (Iso.ret underlying (g .fst))

  cohomology-equivalence : AbGroupEquiv (coHomRedGr d G B) (coHomRedGr d G A)
  cohomology-equivalence .fst = isoToEquiv (ST.setTruncIso pointed-mapping-iso)
  cohomology-equivalence .snd = coHomHom∙ d f .snd

  cohomology-equivalence-is-pullback : cohomology-equivalence .fst .fst
    ≡ coHomFun∙ {G = G} d f
  cohomology-equivalence-is-pullback = refl
