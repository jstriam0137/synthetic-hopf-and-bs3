{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Comparison.TensorProductDistribution where

-- Tensoring distributes over a binary product by actual inverse maps.
-- The forward map has the literal pure-tensor coordinate formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.DirectProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Comparison.TensorEquivalences using (hom-ext)

module Construction {ℓA ℓB ℓC : Level}
  (A : AbGroup ℓA) (B : AbGroup ℓB) (C : AbGroup ℓC) where

  private
    module AS = AbGroupStr (A .snd)
    module BS = AbGroupStr (B .snd)
    module CS = AbGroupStr (C .snd)

  BC : AbGroup _
  BC = AbDirProd B C

  Target : AbGroup _
  Target = AbDirProd (A ⨂ B) (A ⨂ C)

  forward : AbGroupHom (A ⨂ BC) Target
  forward = ⨂→AbGroup-elim-hom Target
    (λ (a , (b , c)) → (a ⊗ b , a ⊗ c))
    (λ a (b , c) (b' , c') → ΣPathP (⊗DistR+⊗ a b b' , ⊗DistR+⊗ a c c'))
    (λ a a' (b , c) → ΣPathP (⊗DistL+⊗ a a' b , ⊗DistL+⊗ a a' c))
    refl

  include-left : AbGroupHom B BC
  include-left .fst b = b , CS.0g
  include-left .snd = makeIsGroupHom λ b b' → ΣPathP (refl , sym (CS.+IdL CS.0g))

  include-right : AbGroupHom C BC
  include-right .fst c = BS.0g , c
  include-right .snd = makeIsGroupHom λ c c' → ΣPathP (sym (BS.+IdL BS.0g) , refl)

  left : AbGroupHom (A ⨂ B) (A ⨂ BC)
  left = inducedHom⨂ idGroupHom include-left

  right : AbGroupHom (A ⨂ C) (A ⨂ BC)
  right = inducedHom⨂ idGroupHom include-right

  backward : AbGroupHom Target (A ⨂ BC)
  backward .fst (x , y) = left .fst x +⊗ right .fst y
  backward .snd = makeIsGroupHom λ (x , y) (x' , y') →
    cong₂ _+⊗_ (IsGroupHom.pres· (left .snd) x x')
      (IsGroupHom.pres· (right .snd) y y')
    ∙ move4 (left .fst x) (left .fst x') (right .fst y) (right .fst y')
        _+⊗_ +⊗Assoc +⊗Comm

  target-left : AbGroupHom (A ⨂ B) Target
  target-left .fst x = x , 0⊗
  target-left .snd = makeIsGroupHom λ x y → ΣPathP (refl , sym (+⊗IdL 0⊗))

  target-right : AbGroupHom (A ⨂ C) Target
  target-right .fst y = 0⊗ , y
  target-right .snd = makeIsGroupHom λ x y → ΣPathP (sym (+⊗IdL 0⊗) , refl)

  forward-left : (x : A ⨂₁ B) → forward .fst (left .fst x) ≡ (x , 0⊗)
  forward-left = hom-ext (compGroupHom left forward) target-left
    (λ a b → ΣPathP (refl , ⊗AnnihilR a))

  forward-right : (y : A ⨂₁ C) → forward .fst (right .fst y) ≡ (0⊗ , y)
  forward-right = hom-ext (compGroupHom right forward) target-right
    (λ a c → ΣPathP (⊗AnnihilR a , refl))

  distribution-iso : Iso (A ⨂₁ BC) (Target .fst)
  distribution-iso .Iso.fun = forward .fst
  distribution-iso .Iso.inv = backward .fst
  distribution-iso .Iso.sec (x , y) =
    IsGroupHom.pres· (forward .snd) (left .fst x) (right .fst y)
    ∙ cong₂ (AbGroupStr._+_ (Target .snd)) (forward-left x) (forward-right y)
    ∙ ΣPathP (+⊗IdR x , +⊗IdL y)
  distribution-iso .Iso.ret = hom-ext (compGroupHom forward backward) idGroupHom
    (λ a (b , c) → sym (⊗DistR+⊗ a (b , CS.0g) (BS.0g , c))
      ∙ cong (_⊗_ {AGr = A} {BGr = BC} a)
          (ΣPathP (BS.+IdR b , CS.+IdL c)))

  equivalence : AbGroupEquiv (A ⨂ BC) Target
  equivalence .fst = isoToEquiv distribution-iso
  equivalence .snd = forward .snd

