{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LowerThird where

-- An exact order-three image detects the 3-primary part of a
-- low class after multiplication by 5120. No chart of S is assumed.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.StableSplit using (Period)
open import StemSeven.FromThree using (S)
open import StemSeven.ThirdSurvival using (Exact; J)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.DetectedThird using (Seed; module For)
import StemSeven.SphereAction as Read3
import StemSeven.SeventhLoops as Read7
import StemSeven.ChainInjection as In
import StemSeven.TorsionTransfer as TT

Class = Σ[ a ∈ fst S ] Exact S a

private
  abstract
    extract : (A B D : Group₀) (p : Period B 15360)
      (low : GroupHom A B) (injective : isInjective low) (high : GroupHom A D)
      (x : fst A) → Exact D (fst high x) → Σ[ a ∈ fst B ] Exact B a
    extract A B D p low injective high x (q , nz) =
      (pos 5120 ℤ[ B ]· fst low x) ,
      (sym (multiply B (fst low x) 3 5120) ∙ p (fst low x)) ,
      (λ e → nz (sym (snd (TT.inverse 3 5120 2 3413 refl) D (fst high x) q)
        ∙ cong (pos 2 ℤ[ D ]·_) (sym (homPresℤ· high x (pos 5120))
          ∙ cong (fst high) (injective _ (homPresℤ· low x (pos 5120) ∙ e))
          ∙ IsGroupHom.pres1 (snd high)) ∙ rUnitℤ· D (pos 2)))

module From (c : Enhanced) where
  module V = For c
  module U = In.On (Enhanced.t c)
  module L = Read3.Read.Along 8 V.Y U.f

  abstract
    convert : Period S 15360 → V.Detected → Class
    convert p (f , z , e) = extract V.G S J p L.read U.injective
      (Read7.Read.Along.read 8 V.Y f) z e

abstract
  witness : Period S 15360 → Seed → T.∥ Class ∥₁
  witness p a = T.rec T.squash₁ (λ c → T.map (From.convert c p) (For.detect c a)) stages
