{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeLeadingBarForms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupHom≡; trivGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)

module At (P Q K : AbGroup ℓ-zero) where
  A = dirProdAb P Q
  private
    module X = AbGroupStr (P .snd)
    module Y = AbGroupStr (Q .snd)
    module Z = AbGroupStr (K .snd)
    full = HomAbGroup A K
    tests : AbGroupHom full (HomAbGroup Q K)
    tests .fst f .fst y = f .fst (X.0g , y)
    tests .fst f .snd = makeIsGroupHom λ a b → cong (f .fst) (λ i → sym (X.+IdL X.0g) i , a Y.+ b)
      ∙ IsGroupHom.pres· (f .snd) (X.0g , a) (X.0g , b)
    tests .snd = makeIsGroupHom λ _ _ → GroupHom≡ refl
  Forms = Group→AbGroup (kerGroup tests) (λ x y → kerGroup≡ tests (AbGroupStr.+Comm (full .snd) (x .fst) (y .fst)))
  form-equal : {x y : Forms .fst} → x .fst ≡ y .fst → x ≡ y
  form-equal = kerGroup≡ tests
  read : AbGroupHom Forms (HomAbGroup P K)
  read .fst f .fst x = f .fst .fst (x , Y.0g)
  read .fst f .snd = makeIsGroupHom λ x y → cong (f .fst .fst) (λ i → x X.+ y , sym (Y.+IdL Y.0g) i)
    ∙ IsGroupHom.pres· (f .fst .snd) (x , Y.0g) (y , Y.0g)
  read .snd = makeIsGroupHom λ _ _ → GroupHom≡ refl
  extend : AbGroupHom (HomAbGroup P K) Forms
  extend .fst h .fst .fst z = h .fst (z .fst)
  extend .fst h .fst .snd = makeIsGroupHom (λ x y → IsGroupHom.pres· (h .snd) _ _)
  extend .fst h .snd = GroupHom≡ (funExt λ _ → IsGroupHom.pres1 (h .snd))
  extend .snd = makeIsGroupHom λ _ _ → kerGroup≡ tests (GroupHom≡ refl)
  vanishes : (f : Forms .fst) (y : Q .fst) → f .fst .fst (X.0g , y) ≡ Z.0g
  vanishes f y = cong (λ h → h .fst y) (f .snd)
  computes : (f : Forms .fst) (x : P .fst) (y : Q .fst) → f .fst .fst (x , y) ≡ read .fst f .fst x
  computes f x y = cong (f .fst .fst) (λ i → sym (X.+IdR x) i , sym (Y.+IdL y) i)
    ∙ IsGroupHom.pres· (f .fst .snd) (x , Y.0g) (X.0g , y)
    ∙ cong (Z._+_ _) (vanishes f y) ∙ Z.+IdR _
  equivalence : AbGroupEquiv Forms (HomAbGroup P K)
  equivalence .fst = isoToEquiv (iso (read .fst) (extend .fst) (λ _ → GroupHom≡ refl)
    (λ f → kerGroup≡ tests (GroupHom≡ (funExt λ z → sym (computes f (z .fst) (z .snd))))))
  equivalence .snd = read .snd

module Step (P Q R K : AbGroup ℓ-zero) (δ : AbGroupHom Q P) (ε : AbGroupHom R Q)
  (d : AbGroupHom (dirProdAb Q R) (dirProdAb P Q))
  (unit-face : (x : Q .fst) → d .fst (x , AbGroupStr.0g (R .snd)) ≡ (δ .fst x , x))
  (positive-face : (x : R .fst) → d .fst (AbGroupStr.0g (Q .snd) , x) ≡ (AbGroupStr.0g (P .snd) , ε .fst x)) where
  module A = At P Q K
  module B = At Q R K
  differential : AbGroupHom A.Forms B.Forms
  differential .fst f .fst = compGroupHom d (f .fst)
  differential .fst f .snd = GroupHom≡ (funExt λ z → cong (f .fst .fst) (positive-face z) ∙ A.vanishes f (ε .fst z))
  differential .snd = makeIsGroupHom λ _ _ → B.form-equal (GroupHom≡ refl)
  adjoint : (f : A.Forms .fst) → B.read .fst (differential .fst f) ≡ compGroupHom δ (A.read .fst f)
  adjoint f = GroupHom≡ (funExt λ z → cong (f .fst .fst) (unit-face z) ∙ A.computes f (δ .fst z) z)
