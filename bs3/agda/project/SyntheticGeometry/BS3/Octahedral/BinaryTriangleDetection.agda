{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.BinaryTriangleDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _or_; false≢true)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.TriangleRewriting as T

or-true : (b c : Bool) → (b or c) ≡ true → (b ≡ true) ⊎ (c ≡ true)
or-true true c h = inl refl
or-true false true h = inr refl
or-true false false h = Empty.rec (false≢true h)

homs-on-generators : {ℓ : Level} {G : Group ℓ}
  (f g : GroupHom B.binary-octahedral-group G)
  → f .fst B.a ≡ g .fst B.a → f .fst B.c ≡ g .fst B.c
  → (x : B.Form) → f .fst x ≡ g .fst x
homs-on-generators {G = G} f g a c x = cong (f .fst) (sym (T.represents x))
  ∙ words (T.positive-spelling x) B.identity
      (IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (g .snd)))
  ∙ cong (g .fst) (T.represents x)
  where
  gens : (s : Bool) → f .fst (T.generator s) ≡ g .fst (T.generator s)
  gens true = a
  gens false = c
  words : (w : List Bool) (b : B.Form) → f .fst b ≡ g .fst b
    → f .fst (T.walk b w) ≡ g .fst (T.walk b w)
  words [] b e = e
  words (s ∷ w) b e = words w (B.multiply b (T.generator s))
    (IsGroupHom.pres· (f .snd) b (T.generator s)
      ∙ cong₂ (GroupStr._·_ (G .snd)) e (gens s)
      ∙ sym (IsGroupHom.pres· (g .snd) b (T.generator s)))

private
  test : B.Form → Bool
  test x = implies (R.rotation-eqb (R.quotient x) R.identity)
    (B.form-eqb x B.identity or B.form-eqb x B.minus-one)

  table : B.all-forms test ≡ true
  table = refl

kernel : (x : B.Form) → R.quotient x ≡ R.identity
  → (x ≡ B.identity) ⊎ (x ≡ B.minus-one)
kernel x e = choose (or-true (B.form-eqb x B.identity) (B.form-eqb x B.minus-one)
  (implies-sound _ _ (B.all-forms-sound test table x)
    (cong (λ r → R.rotation-eqb r R.identity) e)))
  where
  choose : (B.form-eqb x B.identity ≡ true) ⊎ (B.form-eqb x B.minus-one ≡ true)
    → (x ≡ B.identity) ⊎ (x ≡ B.minus-one)
  choose (inl p) = inl (B.form-eqb-sound _ _ p)
  choose (inr p) = inr (B.form-eqb-sound _ _ p)
