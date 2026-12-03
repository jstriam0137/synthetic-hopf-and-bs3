{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TwoElementDifferentialComparison where

-- A detected base hit makes both comparison maps equivalences. Transport
-- the actual group homomorphism, retaining its comparison on every class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

private
  onto : {G H : AbGroup ℓ-zero} (f : AbGroupHom G H)
    (e : AbGroupEquiv AC.Scalars H) → isInIm f (e .fst .fst true) → isSurjective f
  onto {G} {H} f e hit y = at (invEq (e .fst) y) (secEq (e .fst) y)
    where
    at : (b : Bool) → e .fst .fst b ≡ y → isInIm f y
    at false p = PT.∣ AbGroupStr.0g (G .snd) , IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (e .snd)) ∙ p ∣₁
    at true p = PT.map (λ { (x , q) → x , q ∙ p }) hit

module At {A B : AbGroup ℓ-zero} (a : A .fst) (b : B .fst)
  (first : AbGroupEquiv AC.Scalars A) (second : AbGroupEquiv AC.Scalars B)
  (a-one : first .fst .fst true ≡ a) (b-one : second .fst .fst true ≡ b)
  {S T : AbGroup ℓ-zero} (d : AbGroupHom S T)
  (s : AbGroupHom S A) (t : AbGroupHom T B) (si : isInjective s) (ti : isInjective t) where
  Hit = PT.∥ Σ[ x ∈ S .fst ] (s .fst x ≡ a) × (t .fst (d .fst x) ≡ b) ∥₁
  module With (hit : Hit) where
    private
      s-onto : isSurjective s
      s-onto = onto {G = S} {H = A} s first (PT.map (λ { (x , p , q) → x , p ∙ sym a-one }) hit)
      t-onto : isSurjective t
      t-onto = onto {G = T} {H = B} t second (PT.map (λ { (x , p , q) → d .fst x , q ∙ sym b-one }) hit)
    source : AbGroupEquiv S A
    source = BijectionIsoToGroupEquiv (bijIso s si s-onto)
    target : AbGroupEquiv T B
    target = BijectionIsoToGroupEquiv (bijIso t ti t-onto)
    differential : AbGroupHom A B
    differential = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv source)) (compGroupHom d t)
    abstract
      commutes : (x : S .fst) → differential .fst (s .fst x) ≡ t .fst (d .fst x)
      commutes x = cong (λ a → t .fst (d .fst a)) (retEq (source .fst) x)
      base : differential .fst a ≡ b
      base = PT.rec (AbGroupStr.is-set (B .snd) _ _)
        (λ { (x , p , q) → cong (differential .fst) (sym p) ∙ commutes x ∙ q }) hit
