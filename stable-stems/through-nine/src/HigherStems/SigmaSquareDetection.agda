{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.SigmaSquareDetection where

-- The two Sq⁸ witnesses belong to literal suspensions of the actual
-- BS³-induced projection. No abstract generator identification is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Relation.Nullary using (¬_)
import BS3OctonionicProjection as Hopf
import StemSeven.SqEight as Sq
open import HigherStems.SigmaSquare using (σ²; value; stabilizes; class; module R)
import HigherStems.ThreeCellSquare as Three
open import HigherStems.SquareAdem using (sq88)

private
  module W = Sq.On Hopf.projection Hopf.spherical
  module T = Three.Test (W.S.pointed 7) (W.S.pointed 14)
    (W.suspended 8) (W.suspended 15)

  exclude : σ² ≡ const∙ (S₊∙ 30) (S₊∙ 16) → ⊥
  exclude p = T.Extension.impossible (λ a → cong (λ g → fst g a) p) sq88

abstract
  nonzero : ¬ (value ≡ (1π' 30 {A = S₊∙ 16}))
  nonzero p = PT.rec isProp⊥ exclude (Iso.fun ST.PathIdTrunc₀Iso p)

  nonzero-at : (k : ℕ) → ¬ (class k ≡ GroupStr.1g (snd (R.G k)))
  nonzero-at k zero = nonzero
    (sym (retEq (fst (R.stabilize k)) value)
      ∙ cong (invEq (fst (R.stabilize k)))
        (stabilizes k ∙ zero ∙ sym (IsGroupHom.pres1 (snd (R.stabilize k))))
      ∙ retEq (fst (R.stabilize k)) (GroupStr.1g (snd (R.G 0))))
