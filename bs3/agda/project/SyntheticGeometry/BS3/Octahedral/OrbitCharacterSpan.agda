{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.OrbitCharacterSpan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group; compHom)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as C
import SyntheticGeometry.BS3.Octahedral.DiagonalCharacters as D
import SyntheticGeometry.BS3.Octahedral.AxialCharacters as X

module Span {ℓ : Level} (A : AbGroup ℓ) where
  open AbGroupStr (snd A)
  Hom : Group ℓ-zero → Type ℓ
  Hom G = GroupHom G (AbGroup→Group A)

  Compatible : Type ℓ
  Compatible = Σ[ p ∈ (Hom S.Q16 × Hom S.Dic3) ]
    ((x : fst S.Common) → fst (fst p) (fst S.common-q16 x) ≡ fst (snd p) (fst S.common-dic3 x))

  compatible-prop : (p : Hom S.Q16 × Hom S.Dic3)
    → isProp ((x : fst S.Common) → fst (fst p) (fst S.common-q16 x) ≡ fst (snd p) (fst S.common-dic3 x))
  compatible-prop p = isPropΠ (λ x → is-set _ _)

  restriction : Hom C.sign-group × Hom B.binary-octahedral-group → Compatible
  restriction (s , g) =
    (compHom S.Q16 A (compGroupHom C.axial-character s) (compGroupHom S.q16-inclusion g)
    , compHom S.Dic3 A (compGroupHom C.diagonal-character s) (compGroupHom S.dic3-inclusion g))
    , λ x → cong (λ t → fst s t + fst g (fst x)) (C.signs-agree x)

  first : Compatible → Hom S.Q16
  first p = fst (fst p)

  extend-first : Hom S.Q16 → Compatible
  extend-first f = (f , D.extend-common (compGroupHom S.common-q16 f))
    , λ x → sym (D.extension-restricts (compGroupHom S.common-q16 f) x)

  first-equivalence : Compatible ≃ Hom S.Q16
  first-equivalence = isoToEquiv (iso first extend-first (λ _ → refl) back)
    where
    back : (p : Compatible) → extend-first (first p) ≡ p
    back ((f , g) , compatible) = Σ≡Prop compatible-prop
      (ΣPathP (refl , cong D.extend-common (GroupHom≡
        {f = compGroupHom S.common-q16 f} {g = compGroupHom S.common-dic3 g} (funExt compatible))
        ∙ secEq (D.Abelian.diagonal-characters A) g))

  source-equivalence : (Hom C.sign-group × Hom C.sign-group)
    ≃ (Hom C.sign-group × Hom B.binary-octahedral-group)
  source-equivalence = Σ-cong-equiv-snd (λ _ → C.Abelian.global-characters A)

  assembled : (Hom C.sign-group × Hom B.binary-octahedral-group) ≃ Compatible
  assembled = compEquiv (invEquiv source-equivalence)
    (compEquiv (X.Abelian.axial-characters A) (invEquiv first-equivalence))

  assembled-restriction : (p : Hom C.sign-group × Hom B.binary-octahedral-group)
    → fst assembled p ≡ restriction p
  assembled-restriction (s , g) = invEq (congEquiv first-equivalence)
    (secEq first-equivalence _ ∙ GroupHom≡ (funExt λ x → cong (fst s (fst C.axial-character x) +_)
      (cong (λ h → fst h (fst x)) (secEq (C.Abelian.global-characters A) g))))

  orbit-character-restriction : (Hom C.sign-group × Hom B.binary-octahedral-group) ≃ Compatible
  orbit-character-restriction = restriction , subst isEquiv (funExt assembled-restriction) (snd assembled)
