{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.UniqueDiagonalCharacter where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; invGroupIso; GroupIso→GroupHom; GroupHom≡)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group; Group→AbGroup)
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.Octahedral.SignCharacters as C
import SyntheticGeometry.BS3.Octahedral.DiagonalCharacters as D

signs : AbGroup ℓ-zero
signs = Group→AbGroup C.sign-group commutative
  where
  commutative : (x y : Bool) → C.times x y ≡ C.times y x
  commutative true true = refl
  commutative true false = refl
  commutative false true = refl
  commutative false false = refl

detect : {ℓ : Level} (A : AbGroup ℓ)
  (f g : GroupHom S.Dic3 (AbGroup→Group A))
  → ((x : fst S.Common) → fst f (fst S.common-dic3 x) ≡ fst g (fst S.common-dic3 x))
  → f ≡ g
detect A f g equal = sym (secEq chart f)
  ∙ cong (fst chart) (GroupHom≡
      {f = compGroupHom S.common-dic3 f} {g = compGroupHom S.common-dic3 g} (funExt equal))
  ∙ secEq chart g
  where
  chart = D.Abelian.diagonal-characters A

module Square {ℓJ ℓU ℓV ℓL : Level}
  (J : Group ℓJ) (U : Group ℓU) (V : Group ℓV) (L : Group ℓL)
  (ju : GroupHom J U) (jv : GroupHom J V) (lu : GroupHom U L) (lv : GroupHom V L)
  (js : GroupIso J S.Common) (us : GroupIso U S.Q16)
  (vs : GroupIso V S.Dic3) (ls : GroupIso L C.sign-group)
  (jsu : (x : fst J) → Iso.fun (fst us) (fst ju x) ≡ fst S.common-q16 (Iso.fun (fst js) x))
  (jsv : (x : fst J) → Iso.fun (fst vs) (fst jv x) ≡ fst S.common-dic3 (Iso.fun (fst js) x))
  (axial : (x : fst U) → Iso.fun (fst ls) (fst lu x) ≡ fst C.axial-character (Iso.fun (fst us) x))
  (meet : (x : fst J) → fst lu (fst ju x) ≡ fst lv (fst jv x)) where

  f : GroupHom S.Dic3 C.sign-group
  f = compGroupHom (GroupIso→GroupHom (invGroupIso vs))
    (compGroupHom lv (GroupIso→GroupHom ls))

  common : (p : fst S.Common)
    → fst f (fst S.common-dic3 p) ≡ fst C.diagonal-character (fst S.common-dic3 p)
  common p = sym (cong (λ t → Iso.fun (fst ls) (fst lv t)) anchor)
    ∙ cong (Iso.fun (fst ls)) (sym (meet q)) ∙ axial (fst ju q)
    ∙ cong (fst C.axial-character) (jsu q) ∙ C.signs-agree (Iso.fun (fst js) q)
    ∙ cong (λ t → fst C.diagonal-character (fst S.common-dic3 t)) (Iso.sec (fst js) p)
    where
    q = Iso.inv (fst js) p
    anchor : fst jv q ≡ Iso.inv (fst vs) (fst S.common-dic3 p)
    anchor = sym (Iso.ret (fst vs) (fst jv q)) ∙ cong (Iso.inv (fst vs))
      (jsv q ∙ cong (fst S.common-dic3) (Iso.sec (fst js) p))

  diagonal : (x : fst V)
    → Iso.fun (fst ls) (fst lv x) ≡ fst C.diagonal-character (Iso.fun (fst vs) x)
  diagonal x = sym (cong (λ t → Iso.fun (fst ls) (fst lv t)) (Iso.ret (fst vs) x))
    ∙ cong (λ h → fst h (Iso.fun (fst vs) x)) (detect signs f C.diagonal-character common)
