{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedSlantSixteen where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import Cubical.ZCohomology.Groups.SphereProduct as P
open import StemThree.TwoPrimaryReadout using (multiply)
import MixedSignedDegree as Sign
import MixedSlant as S
import MixedSlantCoefficient as C

T = S₊ 2 × S₊ 2
G = coHomGr 4 T
module Top = Sign.At G
module Bot = Sign.At (coHomGr 2 (S₊ 2))
private
  module Gs = GroupStr (snd G)
  exchange = coHomMorph 4 (λ (z : T) → snd z , fst z)
  c = C.product-class
  eight = multₗHom (coHomGroup 4 T) (pos 8)

  even : (a : coHom 4 T) → (-ₕ'^ 2 · 2) a ≡ a
  even = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
    (funExt λ t → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f t))

abstract
  exchange-cross : fst exchange C.product-class ≡ C.product-class
  exchange-cross = gradedComm'-⌣ 2 2 P.H²-S²×S²-genᵣ P.H²-S²×S²-genₗ ∙ even _ ∙ transportRefl _

  eight-times-double : (u v : coHom 4 T) →
    Top.Signed u (pos 8 ℤ[ G ]· v) → Top.Signed v (c +ₕ c) → Top.Signed u (pos 16 ℤ[ G ]· c)
  eight-times-double u v uv vc = Top.chain {a = u} {b = fst eight v} {c = pos 16 ℤ[ G ]· c} uv
    (Top.chain {a = fst eight v} {b = fst eight (c +ₕ c)} {c = pos 16 ℤ[ G ]· c}
      (Top.image eight {a = v} {b = c +ₕ c} vc)
      (inl (cong (fst eight) (cong (c Gs.·_) (sym (Gs.·IdR c))) ∙ sym (multiply G c 8 2))))

module On (φ : typ S.L → coHomK 4) (f : T → typ S.L) where
  module Slant = C.On φ f
  direct : coHom 4 T
  direct = ST.∣ (λ z → φ (f z)) ∣₂

  direct-sixteen : Top.Signed direct (pos 16 ℤ[ G ]· c) →
    Bot.Signed Slant.bottom (pos 16 ℤ[ coHomGr 2 (S₊ 2) ]· C.sphere-class)
  direct-sixteen p = Slant.signed-coefficient (pos 16)
    (Top.chain {a = fst exchange direct} {b = fst exchange (pos 16 ℤ[ G ]· c)} {c = pos 16 ℤ[ G ]· c}
      (Top.image exchange {a = direct} {b = pos 16 ℤ[ G ]· c} p)
      (inl (homPresℤ· exchange c (pos 16) ∙ cong (pos 16 ℤ[ G ]·_) exchange-cross)))
