{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ConnectedDomainPostcomposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Functions.Fibration using (totalEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Connected using (isConnected)
import HopfInvariantOne.Geometry.ConnectedCoverMapping as L

module At (n : ℕ) (X P W : Pointed₀) (f : P →∙ W) (connected : isConnected (suc n) (typ X))
  (level : isOfHLevelFun n (f .fst)) where
  private
    module T = L.Projection n X W connected (fiber (f .fst)) (pt P , f .snd) level
    total : P ≃∙ T.Total
    total .fst = totalEquiv (f .fst)
    total .snd i = f .snd i , (pt P , λ j → f .snd (i ∧ j))
    model = compEquiv (isoToEquiv (pre∘∙equiv {A = X} total)) T.equivalence

    factor : T.project ∘∙ ≃∙map total ≡ f
    factor i = f .fst , rUnit (f .snd) (~ i)

    formula : (h : X →∙ P) → model .fst h ≡ f ∘∙ h
    formula h = T.on-map (≃∙map total ∘∙ h) ∙ sym (∘∙-assoc T.project (≃∙map total) h)
      ∙ cong (_∘∙ h) factor

  comparison : isEquiv (λ (h : X →∙ P) → f ∘∙ h)
  comparison = subst isEquiv (funExt formula) (model .snd)
