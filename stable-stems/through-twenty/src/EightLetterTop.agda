{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterTop where

-- The only possible correction to the James comparison on
-- π₂₅(S⁸) comes from an S²² followed by a third-stem class.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module EighthGapTwentyFive where
  import LoopFibreExtension
  import FibreGapShift
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

  -- One degree further, the comparison fibre is acyclic in
  -- degree 25, even though its homotopy in this degree can be nontrivial.
  open import Cubical.Foundations.Equiv using (fiber)
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.GroupoidLaws using (lUnit)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.HITs.Sn using (S₊; ptSn)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM; 0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; isConnectedEM)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import CellObstruction using (Null)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
  open import EightLetterRestriction using (U; V; module Domain)

  module Over (h : U → V) (c : fiber h refl) (j : S₊ 8 → fiber h refl)
      (cj : isConnectedFun 23 j) (cc : isConnected 9 (fiber h refl)) (A : AbGroup ℓ-zero) where
    private
      Z = EM A 26
      F = fiber h refl
      G = fiber j c

      abstract
        gap : (f : F → Z) → Null f
        gap f = T.rec T.squash₁ (λ { (v , t) → T.map
          (λ q → v (fst c) , sym (funExt t) ∙ cong (λ g x → g (fst x)) q)
          (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 1 5 refl)
            ST.∣ v ∣₂ ST.∣ (λ _ → v (fst c)) ∣₂)) })
          (LoopFibreExtension.On.extend 8 15 12 h j (isConnectedFunSubtr 12 11 j cj)
            (isConnectedFunSubtr 28 4 _ (isConnectedσ 15 {A = S₊∙ 16} (sphereConnected 16)))
            (isConnectedSubtr 25 2 (isConnectedEM {G' = A} 26))
            (isConnectedSubtr 11 16 (isConnectedEM {G' = A} 26)) (hLevelEM A 26) f)

    open FibreGapShift.At 8 23 5 25 c j cj (isConnectedSubtr 6 3 cc) A (hLevelEM A 26)
      (isConnectedSubtr 11 16 (isConnectedEM {G' = A} 26)) gap public using (vanish)

open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import RelativeMultiple using (Killed)
open import EightLetterComparison using (James; Agreement)
import EightLetterFibre
import EighthCorrection
import EightLetterGap

import CyclicMooreTop

module At (one : Killed 2 (π'Gr 22 (S₊∙ 22))) (two : Killed 2 (π'Gr 23 (S₊∙ 22)))
    (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p using (module F; module G; j)
  private
    module K = EighthCorrection.On h p
    module C = EighthGapTwentyFive.Over (fst h) (pt F.fib) (fst j) K.stage-map K.target-connectivity
    module V = EightLetterGap.Given.On one two h p

  abstract
    covers : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁ → CyclicMooreTop.Covers G.fib
    covers chart = CyclicMooreTop.At.On.covers one two G.fib K.stage-connectivity chart
      (K.gap chart) (V.gap chart) C.vanish
