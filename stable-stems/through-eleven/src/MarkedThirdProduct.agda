{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedThirdProduct where

-- Identify the left factor with the projective obstruction from CP³.
-- The right factor is the positive three-class chosen in stem seven.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.FromThree using (S)
open import StemSeven.PrimaryAssembly using (α₃)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.TripleSix using (twelve)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThirdSphereLower using (A; Product; module R; period; marked)
open import ThirdEndpoints using (module Axis)
import StemSeven.EtaPre as Pre
import StemSeven.ThirdWitness as W

compose : fst S → GroupHom W.G A
compose = ST.rec isSetGroupHom (λ g → Pre.With.At.by
  (Cubical.Homotopy.Group.SuspensionMap.suspMap 10
    (Cubical.Homotopy.Group.SuspensionMap.suspMap 9 g)) (S₊∙ 3))

mark : fst A
mark = fst (compose α₃) W.element

private
  module D = Axis 0
  module H = IsGroupHom (snd (compose α₃))
  abstract
    multiple : (x : fst W.G) → Σ[ n ∈ ℕ ] pos n ℤ[ W.G ]· W.element ≡ pos 4 ℤ[ W.G ]· x
    multiple x = fst u , isInjective→isMono double injective
      (homPresℤ· double W.element (pos (fst u)) ∙ snd u)
      where
      y : fst W.G
      y = pos 4 ℤ[ W.G ]· x
      u : Σ[ n ∈ ℕ ] pos n ℤ[ D.G ]· fst double W.element ≡ fst double y
      u = D.multiple _ _ ((sym (homPresℤ· double W.element (pos 3)) ∙ cong (fst double) W.period ∙ IsGroupHom.pres1 (snd double)) , λ z → W.nonzero (injective W.element z))
        (sym (homPresℤ· double y (pos 3)) ∙ cong (fst double) (sym (multiply W.G x 3 4)
          ∙ twelve x) ∙ IsGroupHom.pres1 (snd double))

abstract
  evaluate : (a : S₊∙ 6 →∙ S₊∙ 3) (g : fst S) → fst (compose g) ∣ a ∣₂ ≡ Product a g
  evaluate a = ST.elim (λ _ → ST.isSetPathImplicit) λ g → refl

  three : pos 3 ℤ[ A ]· mark ≡ 1π' 13
  three = sym (homPresℤ· (compose α₃) W.element (pos 3))
    ∙ cong (fst (compose α₃)) W.period ∙ H.pres1

  nonzero : ¬ (mark ≡ 1π' 13)
  nonzero p = T.rec isProp⊥ (λ { (a , nz) → nz
    (sym (snd (inverse 3 4 1 1 refl) A _ (period a))
      ∙ cong (pos 1 ℤ[ A ]·_) (cong (pos 4 ℤ[ A ]·_) (sym (evaluate a α₃))
        ∙ sym (homPresℤ· (compose α₃) ∣ a ∣₂ (pos 4))
        ∙ cong (fst (compose α₃)) (sym (snd (multiple ∣ a ∣₂)))
        ∙ homPresℤ· (compose α₃) W.element (pos (fst (multiple ∣ a ∣₂)))
        ∙ cong (pos (fst (multiple ∣ a ∣₂)) ℤ[ A ]·_) p
        ∙ rUnitℤ· A (pos (fst (multiple ∣ a ∣₂)))) ∙ rUnitℤ· A (pos 1)) }) marked
