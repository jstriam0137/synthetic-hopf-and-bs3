{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangRimLetter where

-- The only sphere letter required in ChangScalar is the suspension
-- of the quaternionic correction up to sign.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LowProducts using (ν)
open import ChangLetters using (module Four)
open import ChangScalar using (letter; module A)
open IsGroupHom

open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Int using (abs→⊎)
open import Cubical.Algebra.Group.ZAction using (ℤ·-negsuc)
open import HigherStems.HopfPrimary using (module Three)
open import StemSeven.JamesEta using (module W₄)
import ChangCorrection as Rim

private
  up = GroupEquiv→GroupHom (Three.stabilize 8)
  b₀ = pos 6 ℤ[ Rim.P ]· ∣ ν 0 ∣₂

  abstract
    lift-mark : fst up b₀ ≡ pos 6 ℤ[ Four.B ]· ∣ ν 8 ∣₂
    lift-mark = homPresℤ· up ∣ ν 0 ∣₂ (pos 6) ∙
      cong (pos 6 ℤ[ Four.B ]·_) (Three.on-representative (ν 0) 8)

abstract
  desuspends : T.∥ (fst up (fst W₄.E Rim.y) ≡ letter) Sum.⊎
    (fst up (Rim.R.inv (fst W₄.E Rim.y)) ≡ letter) ∥₁
  desuspends = T.map (λ { (k , m , p) → Sum.rec
    (λ e → Sum.inl (cong (fst up) (sym (GroupTheory.invInv Rim.P _)
      ∙ cong Rim.R.inv (p ∙ cong (λ j → pos 3 ℤ[ Rim.P ]· (j ℤ[ Rim.P ]· ∣ ν 0 ∣₂)) e
        ∙ sym (multiply Rim.P ∣ ν 0 ∣₂ 3 2))) ∙ presinv (snd up) b₀ ∙ cong A.inv lift-mark))
    (λ e → Sum.inr (cong (fst up) (p ∙ cong (λ j → pos 3 ℤ[ Rim.P ]· (j ℤ[ Rim.P ]· ∣ ν 0 ∣₂)) e
      ∙ cong (pos 3 ℤ[ Rim.P ]·_) (ℤ·-negsuc Rim.P 1 ∣ ν 0 ∣₂)
      ∙ presinv (snd scale) (pos 2 ℤ[ Rim.P ]· ∣ ν 0 ∣₂) ∙ cong Rim.R.inv (sym (multiply Rim.P ∣ ν 0 ∣₂ 3 2)))
      ∙ presinv (snd up) b₀ ∙ cong A.inv lift-mark))
    (abs→⊎ k 2 m) }) Rim.coefficient-six
    where
    open import StemSeven.TorsionTransfer using (module Torsion)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    scale : GroupHom Rim.P Rim.P
    scale = Torsion.scale Rim.P (π'-comm 6 {A = S₊∙ 5}) 3
