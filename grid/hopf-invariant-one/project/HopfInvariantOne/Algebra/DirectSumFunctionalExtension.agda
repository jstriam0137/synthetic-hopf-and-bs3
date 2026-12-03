{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.DirectSumFunctionalExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupHom≡)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Sums

module At (I : Type₀) (J : I → AbGroup ℓ-zero) (H G : AbGroup ℓ-zero)
  (f : (i : I) → AbGroupHom H (HomAbGroup (J i) G)) where
  module S = Sums.Construction I J
  extension : AbGroupHom H (HomAbGroup S.Total G)
  extension .fst x = UP.⊕HIT→H-hom I S.Carrier S.structure G (λ i → f i .fst x)
  extension .snd = makeIsGroupHom λ a b → GroupHom≡ (funExt (S.hom-agreement G
    (extension .fst (AbGroupStr._+_ (H .snd) a b)) (addGroupHom S.Total G (extension .fst a) (extension .fst b))
    (λ i z → cong (λ h → h .fst z) (IsGroupHom.pres· (f i .snd) a b))))
