{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalCharacters where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (true; isSetBool)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupHom≡)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (toℕ; eq-fin-sound; both-true)
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection using (implies; implies-sound)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as C

private
  variable ℓ : Level

strip-third : B.Form → B.Form
strip-third x = fst B.identity , snd x

diagonal-retract : GroupHom S.Dic3 S.Common
diagonal-retract .fst (x , member) = strip-third x , member
diagonal-retract .snd = makeIsGroupHom (λ (x , px) (y , py) →
  Σ≡Prop (λ g → isSetBool (S.common-member g) true)
    (B.form-eqb-sound _ _
      (implies-sound (S.dic3-member y) _
        (implies-sound (S.dic3-member x) _
          (B.all-forms-sound (λ y → implies (S.dic3-member x) (implies (S.dic3-member y)
            (B.form-eqb (strip-third (B.multiply x y)) (B.multiply (strip-third x) (strip-third y)))))
            (B.all-forms-sound
              (λ x → B.all-forms (λ y → implies (S.dic3-member x) (implies (S.dic3-member y)
                (B.form-eqb (strip-third (B.multiply x y)) (B.multiply (strip-third x) (strip-third y)))))) refl x) y)
          px) py)))

retracts-common : (x : fst S.Common)
  → fst diagonal-retract (fst S.common-dic3 x) ≡ x
retracts-common (x , member) = Σ≡Prop (λ g → isSetBool (S.common-member g) true)
  (cong (λ t → t , snd x) (sym (eq-fin-sound 3 (fst x) (fst B.identity)
    (fst (both-true (S.q16-member x) (S.dic3-member x) member)))))

extend-common : {G : Group ℓ} → GroupHom S.Common G → GroupHom S.Dic3 G
extend-common = compGroupHom diagonal-retract

extension-restricts : {G : Group ℓ} (f : GroupHom S.Common G) (x : fst S.Common)
  → fst (extend-common f) (fst S.common-dic3 x) ≡ fst f x
extension-restricts f x = cong (fst f) (retracts-common x)

c3 u3 : fst S.Dic3
c3 = B.c , refl
u3 = B.u , refl

module D = GroupStr (snd S.Dic3)

commutator : {G : Group ℓ} → fst G → fst G → fst G
commutator {G = G} u v = GroupStr._·_ (snd G)
  (GroupStr._·_ (snd G) (GroupStr._·_ (snd G) u v) (GroupStr.inv (snd G) u))
  (GroupStr.inv (snd G) v)

c3-word : c3 ≡ commutator {G = S.Dic3} u3 c3
c3-word = Σ≡Prop (λ g → isSetBool (S.dic3-member g) true) refl

power : fst S.Dic3 → ℕ → fst S.Dic3
power x zero = D.1g
power x (suc n) = x D.· power x n

raw-power : (x : fst S.Dic3) (n : ℕ) → fst (power x n) ≡ B.power (fst x) n
raw-power x zero = refl
raw-power x (suc n) = cong (B.multiply (fst x)) (raw-power x n)

reduce-third : (x : fst S.Dic3)
  → x ≡ fst S.common-dic3 (fst diagonal-retract x) D.· power c3 (toℕ (fst (fst x)))
reduce-third (x , member) = Σ≡Prop (λ g → isSetBool (S.dic3-member g) true)
  (B.checked-unary (idfun B.Form)
    (λ x → B.multiply (strip-third x) (B.power B.c (toℕ (fst x)))) refl x
    ∙ cong (B.multiply (strip-third x)) (sym (raw-power c3 (toℕ (fst x)))))

module Abelian (A : AbGroup ℓ) where
  open AbGroupStr (snd A)

  commutes-away : (f : GroupHom S.Dic3 (AbGroup→Group A)) (u v : fst S.Dic3)
    → fst f (commutator {G = S.Dic3} u v) ≡ 0g
  commutes-away f u v = IsGroupHom.pres· (snd f) ((u D.· v) D.· D.inv u) (D.inv v)
    ∙ cong₂ _+_
        (IsGroupHom.pres· (snd f) (u D.· v) (D.inv u)
          ∙ cong₂ _+_ (IsGroupHom.pres· (snd f) u v) (IsGroupHom.presinv (snd f) u)
          ∙ C.Abelian.conjugation A (fst f u) (fst f v))
        (IsGroupHom.presinv (snd f) v)
    ∙ +InvR (fst f v)

  c3-zero : (f : GroupHom S.Dic3 (AbGroup→Group A)) → fst f c3 ≡ 0g
  c3-zero f = cong (fst f) c3-word ∙ commutes-away f u3 c3

  power-zero : (f : GroupHom S.Dic3 (AbGroup→Group A)) (n : ℕ)
    → fst f (power c3 n) ≡ 0g
  power-zero f zero = IsGroupHom.pres1 (snd f)
  power-zero f (suc n) = IsGroupHom.pres· (snd f) c3 (power c3 n)
    ∙ cong₂ _+_ (c3-zero f) (power-zero f n) ∙ +IdL 0g

  diagonal-characters : GroupHom S.Common (AbGroup→Group A)
    ≃ GroupHom S.Dic3 (AbGroup→Group A)
  diagonal-characters = isoToEquiv (iso extend-common restrict section retraction)
    where
    restrict : GroupHom S.Dic3 (AbGroup→Group A) → GroupHom S.Common (AbGroup→Group A)
    restrict = compGroupHom S.common-dic3
    section : (f : GroupHom S.Dic3 (AbGroup→Group A)) → extend-common (restrict f) ≡ f
    section f = GroupHom≡ (funExt λ x → sym
      (cong (fst f) (reduce-third x)
      ∙ IsGroupHom.pres· (snd f) _ _
      ∙ cong (fst f (fst S.common-dic3 (fst diagonal-retract x)) +_)
          (power-zero f (toℕ (fst (fst x)))) ∙ +IdR _))
    retraction : (f : GroupHom S.Common (AbGroup→Group A)) → restrict (extend-common f) ≡ f
    retraction f = GroupHom≡ (funExt (extension-restricts f))
