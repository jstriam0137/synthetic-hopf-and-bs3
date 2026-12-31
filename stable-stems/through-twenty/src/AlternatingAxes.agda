{-# OPTIONS --safe --cubical --guardedness #-}
module AlternatingAxes where

-- A map from a binary plane to four binary coordinates includes
-- the first and third axes as soon as it does so on the two generators.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import BinaryFlagChart as B
open B using () renaming (Plane to Klein)
open IsGroupHom

i j : fst Klein
i = fone , fzero
j = fzero , fone

include : fst Klein → fst B.Four
include (x , y) = x , fzero , y , fzero

project : fst B.Four → fst Klein
project (x , _ , y , _) = x , y

module Given {X Y : Group₀} (a : GroupEquiv Klein X) (b : GroupEquiv B.Four Y) (g : GroupHom X Y)
  (star : fst g (fst (fst a) i) ≡ fst (fst b) B.i)
  (high : fst g (fst (fst a) j) ≡ fst (fst b) B.k) where
  private
    module L = GroupStr (snd Y)
    f = compGroupHom (GroupEquiv→GroupHom a) g
    Eq : fst Klein → Type₀
    Eq t = fst f t ≡ fst (fst b) (include t)

  abstract
    marked : (t : fst Klein) → Eq t
    marked (x , y) = ℤ/2-elim {A = λ a → Eq (a , y)}
      (ℤ/2-elim {A = λ b → Eq (fzero , b)} (pres1 (snd f) ∙ sym (pres1 (snd b))) high y)
      (ℤ/2-elim {A = λ b → Eq (fone , b)} star
        (pres· (snd f) i j ∙ cong₂ L._·_ star high ∙ sym (pres· (snd b) B.i B.k)) y) x

    retract : (x : fst X) →
      fst (fst a) (project (invEq (fst b) (fst g x))) ≡ x
    retract x = cong (fst (fst a) ∘ project) (cong (invEq (fst b))
      (cong (fst g) (sym (secEq (fst a) x)) ∙ marked t)
      ∙ retEq (fst b) (include t)) ∙ secEq (fst a) x
      where
      t : fst Klein
      t = invEq (fst a) x

    injective : isInjective g
    injective x e = sym (retract x) ∙ cong (λ z → fst (fst a) (project (invEq (fst b) z)))
      (e ∙ sym (pres1 (snd b))) ∙ cong (fst (fst a) ∘ project)
        (retEq (fst b) (GroupStr.1g (snd B.Four))) ∙ pres1 (snd a)
