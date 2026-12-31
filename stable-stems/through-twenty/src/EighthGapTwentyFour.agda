{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighthGapTwentyFour where

import LoopFibreExtension
import FibreGapShift
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

-- The first comparison fibre has a gap in degree twenty-five. This
-- removes degree twenty-four from its relative fibre, with all coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import CellObstruction using (Null)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import EightLetterRestriction using (U; V; module Domain)

module Over (h : U → V) (c : fiber h refl) (j : S₊ 8 → fiber h refl)
    (cj : isConnectedFun 23 j) (cc : isConnected 9 (fiber h refl)) (A : AbGroup ℓ-zero) where
  private
    Z = EM A 25
    F = fiber h refl
    G = fiber j c

    abstract
      gap : (f : F → Z) → Null f
      gap f = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ q → v (fst c) , sym (funExt t) ∙ cong (λ g x → g (fst x)) q)
        (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 0 6 refl)
          ST.∣ v ∣₂ ST.∣ (λ _ → v (fst c)) ∣₂)) })
        (LoopFibreExtension.On.extend 8 15 11 h j (isConnectedFunSubtr 11 12 j cj)
          (isConnectedFunSubtr 27 5 _ (isConnectedσ 15 {A = S₊∙ 16} (sphereConnected 16)))
          (isConnectedSubtr 25 1 (isConnectedEM {G' = A} 25))
          (isConnectedSubtr 11 15 (isConnectedEM {G' = A} 25)) (hLevelEM A 25) f)

  open FibreGapShift.At 8 23 4 24 c j cj (isConnectedSubtr 5 4 cc) A (hLevelEM A 25)
    (isConnectedSubtr 11 15 (isConnectedEM {G' = A} 25)) gap public using (vanish)
