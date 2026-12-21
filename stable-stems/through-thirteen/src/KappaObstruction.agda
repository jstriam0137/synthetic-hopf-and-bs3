{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaObstruction where

-- A zero residue supplies both a compatible system and an extension
-- across its four-cell complex. Reading ε in Cη on the bottom sphere
-- gives the doubled composite to which the secondary tests apply.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.DegreeTwoSquareDetection using (doubling)
open import EpsilonBracket using (Representative; module On)
open import KappaMark using (κ₂)
open import KappaAugmented using (Required)
import KappaComplexCells as Cells
import KappaEpsilon as E
import KappaExtension as Ext
import SigmaResidue as R

Test : Type₁
Test = (η : S₊∙ 19 →∙ S₊∙ 18) (V : S₊∙ 23 →∙ PointedArrow.Cofiber η)
  (h : S₊∙ 26 →∙ S₊∙ 23) {i : 2 ≤ 18} {j : 4 ≤ 20} {k : 4 ≤ 24} →
  Witness (PointedArrow.Cofiber η) 18 2 i →
  Witness (PointedArrow.Cofiber (connecting∙ (fst η) ∘∙ V)) 20 4 j →
  Witness (PointedArrow.Cofiber (suspMap 25 h)) 24 4 k →
  {Y : Pointed₀} → Required Y → (v : Y →∙ S₊∙ 18) (b : S₊∙ 26 →∙ Y) →
  PointedArrow.quotient η ∘∙ (v ∘∙ b) ≡ (V ∘∙ h) ∘∙ doubling 25 → ⊥

private
  abstract
    exclude : Test → κ₂ ≡ R.zero → (w : Representative) → On.Four.System w → ⊥
    exclude test z w (p , q , r , s , t) = T.rec2 isProp⊥
      (λ { (v , e) (V , mark , d) →
        test E.η₁₈ V E.h E.first (E.second V mark) E.third
          (Cells.For.At.required w p q r s t) v A.bottom (cong (E.i ∘∙_) e ∙ d) })
      (transport A.criterion z) (E.comparison w)
      where module A = Ext.For.At w p q r s t

abstract
  close : Test → ¬ (κ₂ ≡ R.zero)
  close test z = T.rec isProp⊥ (λ { (w , c) →
    T.rec isProp⊥ (λ { (a , _) → exclude test z w a }) c }) (transport R.bracket-zero z)
