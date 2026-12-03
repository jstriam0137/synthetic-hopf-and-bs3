{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Comparison.QuotientImage where

-- Effectiveness of the actual image quotient.  In particular, vanishing
-- of a class produces only a merely inhabited boundary fiber.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (_/Im_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Relation.Binary.Base using (module BinaryRelation)
open BinaryRelation using (isEquivRel; equivRel)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ

module ImageQuotient {ℓ : Level} (A B : AbGroup ℓ)
  (d : AbGroupHom A B) where

  private
    module Ag = AbGroupStr (A .snd)
    module Bg = AbGroupStr (B .snd)
    module BT = GroupTheory (AbGroup→Group B)
    module dh = IsGroupHom (d .snd)

  Quotient : AbGroup ℓ
  Quotient = B /Im d

  module Qg = AbGroupStr (Quotient .snd)

  class : B .fst → Quotient .fst
  class = SQ.[_]

  Relation : B .fst → B .fst → Type ℓ
  Relation x y = isInIm d (x Bg.- y)

  relation-refl : (x : B .fst) → Relation x x
  relation-refl x = PT.∣ Ag.0g , dh.pres1 ∙ sym (Bg.+InvR x) ∣₁

  private
    negate-difference : (x y : B .fst)
      → Bg.- (x Bg.- y) ≡ y Bg.- x
    negate-difference x y = BT.invDistr x (Bg.- y)
      ∙ cong (λ z → z Bg.+ (Bg.- x)) (BT.invInv y)

    add-difference : (x y z : B .fst)
      → (x Bg.- y) Bg.+ (y Bg.- z) ≡ x Bg.- z
    add-difference x y z =
      sym (Bg.+Assoc x (Bg.- y) (y Bg.- z))
      ∙ cong (Bg._+_ x) (Bg.+Assoc (Bg.- y) y (Bg.- z))
      ∙ cong (λ w → x Bg.+ (w Bg.+ (Bg.- z))) (Bg.+InvL y)
      ∙ cong (Bg._+_ x) (Bg.+IdL (Bg.- z))

  relation-sym : (x y : B .fst) → Relation x y → Relation y x
  relation-sym x y = PT.map λ (a , da) → Ag.- a ,
    dh.presinv a ∙ cong Bg.-_ da ∙ negate-difference x y

  relation-trans : (x y z : B .fst)
    → Relation x y → Relation y z → Relation x z
  relation-trans x y z r s = PT.rec PT.squash₁
    (λ (a , da) → PT.map (λ (b , db) →
      a Ag.+ b , dh.pres· a b ∙ cong₂ Bg._+_ da db
        ∙ add-difference x y z) s) r

  relation-equivalence : isEquivRel Relation
  relation-equivalence = equivRel relation-refl relation-sym relation-trans

  class-equality→relation : (x y : B .fst)
    → class x ≡ class y → Relation x y
  class-equality→relation = SQ.effective
    (λ _ _ → PT.squash₁) relation-equivalence

  private
    subtract-zero : (x : B .fst) → x Bg.- Bg.0g ≡ x
    subtract-zero x = cong (Bg._+_ x) BT.inv1g ∙ Bg.+IdR x

  class-zero→image : (x : B .fst)
    → class x ≡ Qg.0g → isInIm d x
  class-zero→image x p = PT.map
    (λ (a , da) → a , da ∙ subtract-zero x)
    (class-equality→relation x Bg.0g p)

  image→class-zero : (x : B .fst)
    → isInIm d x → class x ≡ Qg.0g
  image→class-zero x w = SQ.eq/ x Bg.0g
    (PT.map (λ (a , da) → a , da ∙ sym (subtract-zero x)) w)

  classHom : AbGroupHom B Quotient
  classHom = class , makeIsGroupHom (λ _ _ → refl)

  class-surjective : isSurjective classHom
  class-surjective = SQ.elimProp (λ _ → PT.squash₁)
    (λ x → PT.∣ x , refl ∣₁)
