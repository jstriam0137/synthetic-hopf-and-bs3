{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.TwoElementCharacter where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; false≢true; isSetBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.AxialCharacters as A
import SyntheticGeometry.BS3.Octahedral.SignCharacters as C

private
  cases : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  cases true = inl refl
  cases false = inr refl

axis-character : (h : GroupHom S.Q16 C.sign-group)
  → ((b : Bool) → PT.∥ fiber (h .fst) b ∥₁)
  → h .fst A.a16 ≡ true → (g : S.Q16 .fst) → h .fst g ≡ C.axial-character .fst g
axis-character h onto turn = PT.rec (isPropΠ (λ _ → isSetBool _ _))
  produce (onto false)
  where
  produce : fiber (h .fst) false → (g : S.Q16 .fst) → h .fst g ≡ C.axial-character .fst g
  produce (g , pg) x = cong (λ h → h .fst x) (A.on-generators h C.axial-character turn edge)
    where
    edge : h .fst A.u16 ≡ false
    edge = choose (cases (h .fst A.u16))
      where
      choose : (h .fst A.u16 ≡ true) ⊎ (h .fst A.u16 ≡ false) → h .fst A.u16 ≡ false
      choose (inl q) = Empty.rec (false≢true
        (sym pg ∙ cong (λ h → h .fst g) (A.on-generators h trivGroupHom turn q)))
      choose (inr p) = p
