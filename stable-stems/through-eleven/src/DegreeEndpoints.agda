{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DegreeEndpoints where

-- For a Toda bracket with a scalar at one end, vanishing persists
-- when the other two maps are multiplied independently on the outside.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import StemThree.TwoPrimaryReadout using (multiply)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import TodaSlide
import TodaLifting

Zero : {A B C D : Pointed₀} → (C →∙ D) → (B →∙ C) → (A →∙ B) → Type₀
Zero f g h = Toda.Bracket.Member f g h ST.∣ const∙ _ _ ∣₂

private
  abstract
    post : {A B C D E : Pointed₀} (a : D →∙ E) (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) →
      Zero f g h → Zero (a ∘∙ f) g h
    post a f g h z = subst (Toda.Bracket.Member (a ∘∙ f) g h)
      (cong ST.∣_∣₂ (snd (post∘∙ _ a))) (Natural.Post.member a f g h _ z)

    pre : {A B C D E : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (a : E →∙ A) →
      Zero f g h → Zero f g (h ∘∙ a)
    pre f g h a z = subst (Toda.Bracket.Member f g (h ∘∙ a))
      (cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))) (Natural.Pre.member f g h a _ z)

    middle : {A B C D : Pointed₀} (f : C →∙ D) (g g' : B →∙ C) (h : A →∙ B) →
      ST.∣ g ∣₂ ≡ ST.∣ g' ∣₂ → Zero f g h → Zero f g' h
    middle f g g' h e z = T.rec T.squash₁ (λ p → subst (λ u → Zero f u h) p z)
      (Iso.fun ST.PathIdTrunc₀Iso e)

    commute : (m a b : ℕ) → ST.∣ degree m a ∘∙ degree m b ∣₂ ≡ ST.∣ degree m b ∘∙ degree m a ∣₂
    commute m a b = source-degree m b (degree m a)
      ∙ cong (pos b ℤ[ G ]·_) (sym (pinchMultiple-class m a (idfun∙ _)))
      ∙ sym (multiply G u b a) ∙ cong (λ n → pos n ℤ[ G ]· u) (·-comm b a)
      ∙ multiply G u a b ∙ cong (pos a ℤ[ G ]·_) (pinchMultiple-class m b (idfun∙ _))
      ∙ sym (source-degree m a (degree m b))
      where
      open import Cubical.Algebra.Group.Base using (Group₀)
      G : Group₀
      G = π'Gr m (S₊∙ (suc m))
      u : fst G
      u = ST.∣ idfun∙ _ ∣₂

module At {m d : ℕ} {B : Pointed₀} (f f' : B →∙ S₊∙ (suc d)) (g g' : S₊∙ (suc m) →∙ B)
  (k a b : ℕ) (u : ST.∣ degree d a ∘∙ f ∣₂ ≡ ST.∣ f' ∣₂)
  (v : ST.∣ g ∘∙ degree m b ∣₂ ≡ ST.∣ g' ∣₂) where
  private
    D = degree d k
    M = degree m k
    A = degree d a
    C = degree m b

  abstract
    left : Zero D f g → Zero D f' g'
    left z = Natural.SameRightClass.member D f' (g ∘∙ C) g' v _ (pre D f' g C
      (TodaSlide.Left.middle D A f g f' u _ (Variation.SameLeftClass.member
        (A ∘∙ D) (D ∘∙ A) f g (commute _ a k) _ (post A D f g z))))

    right : Zero f g M → Zero f' g' M
    right z = middle f' (g ∘∙ C) g' M v (TodaLifting.Right.member f' g C M _
      (Natural.SameRightClass.member f' g (M ∘∙ C) (C ∘∙ M) (commute _ k b) _
        (pre f' g M C (Variation.SameLeftClass.member (A ∘∙ f) f' g M u _ (post A f g M z)))))
