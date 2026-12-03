{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.PairedTensorEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom; GroupEquiv→GroupHom)

module Evaluate (A X U : AbGroup ℓ-zero) (f : AbGroupHom A (HomAbGroup X U)) where
  hom : AbGroupHom (A ⨂ X) U
  hom = ⨂→AbGroup-elim-hom U (λ ax → f .fst (ax .fst) .fst (ax .snd))
    (λ a x y → IsGroupHom.pres· (f .fst a .snd) x y)
    (λ a b x → cong (λ h → h .fst x) (IsGroupHom.pres· (f .snd) a b))
    (IsGroupHom.pres1 (f .fst _ .snd))
module At (A B X Y U V : AbGroup ℓ-zero)
          (f : AbGroupHom A (HomAbGroup X U)) (g : AbGroupHom B (HomAbGroup Y V)) where
  private
    middle : AbGroupHom (B ⨂ (X ⨂ Y)) (X ⨂ (B ⨂ Y))
    middle = compGroupHom assocHom⁻ (compGroupHom (inducedHom⨂ (GroupEquiv→GroupHom ⨂-comm) idGroupHom) assocHom)
    exchange : AbGroupHom ((A ⨂ B) ⨂ (X ⨂ Y)) ((A ⨂ X) ⨂ (B ⨂ Y))
    exchange = compGroupHom assocHom (compGroupHom (inducedHom⨂ idGroupHom middle) assocHom⁻)
  pair : AbGroupHom ((A ⨂ B) ⨂ (X ⨂ Y)) (U ⨂ V)
  pair = compGroupHom exchange (inducedHom⨂ (Evaluate.hom A X U f) (Evaluate.hom B Y V g))
  pure : (a : A .fst) (b : B .fst) (x : X .fst) (y : Y .fst) →
    pair .fst ((a ⊗ b) ⊗ (x ⊗ y)) ≡ (f .fst a .fst x ⊗ g .fst b .fst y)
  pure a b x y = refl
