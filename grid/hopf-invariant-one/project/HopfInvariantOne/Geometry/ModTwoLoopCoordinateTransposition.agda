{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ModTwoLoopCoordinateTransposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (flipSquare; flipSquareEquiv; sym≡flipSquare)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import Cubical.Homotopy.Loopspace using (Ω)
import HopfInvariantOne.Geometry.EMModTwoRigidity as Rigidity

module At (d : ℕ) where
  private
    K = EM∙ ℤ/2
    D = Ω (Ω (K (2 + d)))
    coordinate : K d ≡ D
    coordinate = EM≃ΩEM+1∙ d ∙ cong Ω (EM≃ΩEM+1∙ (suc d))
    swap : D ≃∙ D
    swap .fst = flipSquareEquiv
    swap .snd = refl
  abstract
    transpose : ≃∙map swap ≡ idfun∙ D
    transpose = subst Rigidity.PointedEquivalenceRigid coordinate (Rigidity.EM-mod2-self-equivalence-identity d) swap
    on-square : (u : typ D) → flipSquare u ≡ u
    on-square u = cong (λ h → h .fst u) transpose
    inverse : (u : typ D) → sym u ≡ u
    inverse u = sym≡flipSquare u ∙ on-square u
    on-coordinate : {X : Pointed₀} (f : X →∙ D) → ≃∙map swap ∘∙ f ≡ f
    on-coordinate f = cong (_∘∙ f) transpose ∙ ∘∙-idʳ f
