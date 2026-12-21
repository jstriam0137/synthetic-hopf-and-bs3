{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SigmaResidue where

-- Read divisibility and equality of residues at the first stable
-- sphere, without choosing representatives of arbitrary cosets.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Relation.Binary.Base using (module BinaryRelation)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import StemSeven.TorsionTransfer using (module Torsion)
open import KappaMark using (ModTwo; κ₂; project; detects)
open import KappaOrbit using (G; Same)
open import KappaConstruction using (Kappa)
open import KappaSeparation using (σ²₂)
import SigmaIndivisible
import MarkedSigmaSquare as Mark
open IsGroupHom

private
  module A = GroupStr (snd G)
  d = Torsion.scale G (π'-comm 28 {A = S₊∙ 16}) 2
  D = fst d
  open BinaryRelation Same
  abstract
    relation : isEquivRel
    relation = equivRel
      (λ x → T.∣ A.1g , cong (A._· x) (pres1 (snd d)) ∙ A.·IdL x ∣₁)
      (λ x y → T.map λ { (u , t) → A.inv u ,
        cong₂ A._·_ (presinv (snd d) u) (sym t)
        ∙ A.·Assoc _ _ _ ∙ cong (A._· x) (A.·InvL _) ∙ A.·IdL _ })
      (λ x y z → T.map2 λ { (u , t) (v , s) → v A.· u ,
        cong (A._· x) (pres· (snd d) v u) ∙ sym (A.·Assoc _ _ _)
        ∙ cong (D v A.·_) t ∙ s })


import Cubical.Data.Empty

zero : ModTwo
zero = project A.1g

abstract
  same : (x y : fst G) → (project x ≡ project y) ≡ Same x y
  same x y = hPropExt (Q.squash/ _ _) T.squash₁
    (Q.effective {R = Same} (λ _ _ → T.squash₁) relation x y) (Q.eq/ x y)

  divisible : (x : fst G) → (zero ≡ project x) ≡ isInIm d x
  divisible x = same A.1g x ∙ hPropExt T.squash₁ T.squash₁
    (T.map λ { (u , e) → u , sym (A.·IdR (D u)) ∙ e })
    (T.map λ { (u , e) → u , A.·IdR (D u) ∙ e })

  nonzero : ¬ (σ²₂ ≡ zero)
  nonzero e = T.rec Cubical.Data.Empty.isProp⊥
    (λ { (v , t) → SigmaIndivisible.indivisible v (sym t) })
    (transport (divisible Mark.value) (sym e))

  bracket-zero : (κ₂ ≡ zero) ≡ Kappa A.1g
  bracket-zero = hPropExt (Q.squash/ _ _) T.squash₁
    (λ t → transport (sym (detects A.1g)) (sym t)) (λ m → sym (transport (detects A.1g) m))
