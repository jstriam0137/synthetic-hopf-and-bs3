{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenSevenKernel where

-- The same fourth-stem calculation removes both possible errors.
-- It kills the first coordinate in the octonionic splitting and
-- the source of the attaching homomorphism in the James stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import BS3OctonionicProjection using (projection)
open import StableStems.Vanishing using (fourth-stem)
open import SuspensionComposition using (iterate)
import StemSeven.OddKernel as Rim
import OctonionicSplitting as Oct
open IsGroupHom using (pres1)

A = π'Gr 17 (S₊∙ 7)
B = π'Gr 18 (S₊∙ 8)
E₇ = suspMapπ'Hom {A = S₊∙ 7} 17
E₈ = suspMapπ'Hom {A = S₊∙ 8} 18
double = iterate 17 6 2

private
  module V = GroupStr (snd B)
  module K = Rim.Step 6 17
  post = π'∘∙Hom 18 projection
  e = fst (Oct.splitting 17)
  read : fst B → fst A
  read x = snd (invEq e x)

  abstract
    formula : (a : fst (π'Gr 18 (S₊∙ 15))) (x : fst A) →
      fst e (a , x) ≡ fst E₇ x
    formula a x = Oct.formula 17 a x ∙ cong (V._· fst E₇ x)
      (cong (fst post) (isContr→isProp (fourth-stem 9) a _) ∙ pres1 (snd post)) ∙ V.·IdL _

    section′ : (v : fst B) → fst E₇ (read v) ≡ v
    section′ v = sym (formula (fst (invEq e v)) (read v)) ∙ secEq e v

    retract : (x : fst A) → read (fst E₇ x) ≡ x
    retract x = cong read (sym (formula (1π' 19) x)) ∙ cong snd (retEq e _)

seven : GroupEquiv A B
seven = (fst E₇ , isoToIsEquiv (iso (fst E₇) read section′ retract)) , snd E₇

abstract
  eight : isInjective E₈
  eight x p = T.rec (S.squash₂ _ _) (λ { (v , q) → sym q
    ∙ cong (fst K.column) (isContr→isProp (fourth-stem 9) v _) ∙ pres1 (snd K.column) })
    (K.trace (3 , refl) (2 , refl) x p)

  injective : isInjective double
  injective x p = sym (retract x)
    ∙ cong read (eight (fst E₇ x) p ∙ sym (pres1 (snd E₇))) ∙ retract (1π' 18)
