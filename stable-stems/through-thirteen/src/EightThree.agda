{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightThree where

-- The two product vanishings hold for ALL classes in stems 8 and 3.
-- In one order this already holds on S⁷. In the other order we use
-- the join interchange on S¹⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import StableStems.Vanishing using (fourth-stem)
open import SuspensionComposition using (raise)
open import Epsilon using (ε; detect)
open import StemEight using (i₊; q₊)
open import EighthClassification using (cone)
import ConeMarked as M
import NuEpsilon
import EpsilonNu
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = PointedArrow M.η₁₀
  S = S₊∙ 7
  i = A.quotient
  abstract
    composite : (x : π' 18 (S₊∙ 10)) → fst q₊ (fst i₊ x) ≡ 1π' 18
    composite = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (constantPointed≡ (M.q ∘∙ (i ∘∙ u))
        (funExt λ _ → sym (merid (pt (S₊∙ 11)))))

  module Over (f : S₊∙ 10 →∙ S) (p : f ∘∙ M.η₁₀ ≡ const∙ _ _) where
    D = A.specified-extension f p
    post = π'∘∙Hom 17 D
    abstract
      restrict : (x : π' 18 (S₊∙ 10)) → fst post (fst i₊ x) ≡ fst (π'∘∙Hom 17 f) x
      restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (sym (∘∙-assoc D i u) ∙ cong (_∘∙ u) (A.specified-extension-codomain f p))

      vanish : (x : π' 18 (S₊∙ 10)) → fst (π'∘∙Hom 17 f) x ≡ 1π' 18
      vanish x = sym (restrict x) ∙ Sum.rec
        (λ z → cong (fst post) z ∙ pres1 (snd post))
        (λ z → cong (fst post) (z ∙ sym detect) ∙ restrict ε ∙ NuEpsilon.vanish f)
        (cone (fst i₊ x) (composite x))

abstract
  left : (f : S₊∙ 10 →∙ S₊∙ 7) (x : π' 18 (S₊∙ 10)) →
    fst (π'∘∙Hom 17 f) x ≡ 1π' 18
  left f x = T.rec (ST.squash₂ _ _) (λ p → Over.vanish f p x)
    (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (fourth-stem 1) ∣ f ∘∙ M.η₁₀ ∣₂ _))

  right : (g : S₊∙ 18 →∙ S₊∙ 10) (f : S₊∙ 10 →∙ S₊∙ 7) →
    ∣ raise 17 9 8 g ∘∙ raise 9 6 19 f ∣₂ ≡ 1π' 29
  right g f = EpsilonNu.Mixed.reverse-zero f g (left f ∣ g ∣₂)
