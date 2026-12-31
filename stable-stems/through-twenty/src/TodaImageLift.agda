{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaImageLift where

-- A determinate triple Toda value desuspends whenever its three
-- entries desuspend and suspension reflects the two adjacent zeros.
-- The bottom bracket need not be determinate. Its mere inhabitant
-- suffices, and its sign is corrected before taking the image.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInjective)
open import SuspensionComposition using (S; iterate; raise; module Post)
open import SpectrumDescent using (outer)
open import StableTodaLift using (double; module Raise)
import HigherStems.Toda as Toda
open IsGroupHom

module Classes where
  abstract
    on-map : (a b k : ℕ) (f : S a →∙ S b) → fst (iterate a b k) ∣ f ∣₂ ≡ ∣ raise a b k f ∣₂
    on-map a b zero f = refl
    on-map a b (suc k) f = cong (fst (suspMapπ'Hom {A = S (k + b)} (k + a))) (on-map a b k f)

    realize-from : (a b k : ℕ) (u : S (k + a) →∙ S (k + b)) (v : fst (π'Gr a (S b))) →
      fst (iterate a b k) v ≡ ∣ u ∣₂ →
      T.∥ Σ[ f ∈ (S a →∙ S b) ] Σ[ e ∈ ∣ f ∣₂ ≡ v ] raise a b k f ≡ u ∥₁
    realize-from a b k u = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ f p →
      T.map (λ q → f , refl , q) (Iso.fun ST.PathIdTrunc₀Iso (sym (on-map a b k f) ∙ p))

    realize : (a b k : ℕ) (u : S (k + a) →∙ S (k + b)) → isInIm (iterate a b k) ∣ u ∣₂ →
      T.∥ Σ[ f ∈ (S a →∙ S b) ] raise a b k f ≡ u ∥₁
    realize a b k u = T.rec T.squash₁ (λ { (v , t) →
      T.map (λ { (f , p , q) → f , q }) (realize-from a b k u v t) })

    zero-below : (a b c k : ℕ) (f : S b →∙ S c) (g : S a →∙ S b) →
      isInjective (iterate a c k) →
      ∣ raise b c k f ∘∙ raise a b k g ∣₂ ≡ 1π' (suc (k + a)) →
      ∣ f ∘∙ g ∣₂ ≡ 1π' (suc a)
    zero-below a b c k f g inj p = inj _
      (Post.natural a b c f k ∣ g ∣₂
        ∙ cong (fst (π'∘∙Hom (k + a) (raise b c k f))) (on-map a b k g) ∙ p)

open Classes

module At (a b c d : ℕ) where
  private module Bottom = GroupStr (snd (π'Gr (suc a) (S d)))

  module By (k : ℕ) where
    private
      module Top = GroupStr (snd (π'Gr (suc (k + a)) (S (k + d))))
      up = outer a d k

    Lift = (f : S c →∙ S d) (g : S b →∙ S c) (h : S a →∙ S b)
      (x : Toda.Bracket.Classes f g h) → Toda.Bracket.Member f g h x →
      T.∥ Σ[ y ∈ fst (π'Gr (suc a) (S d)) ] Raise.Br.Member f g h k (fst up y) ∥₁

    module Given (lift-bracket : Lift)
        (left : isInjective (iterate b d k)) (right : isInjective (iterate a c k)) where
      abstract
        image : (u : S (k + c) →∙ S (k + d)) (v : S (k + b) →∙ S (k + c))
          (w : S (k + a) →∙ S (k + b)) →
          isInIm (iterate c d k) ∣ u ∣₂ → isInIm (iterate b c k) ∣ v ∣₂ → isInIm (iterate a b k) ∣ w ∣₂ →
          (z : Toda.Bracket.Classes u v w) → Toda.Bracket.Member u v w z →
          ((y : Toda.Bracket.Classes u v w) → Toda.Bracket.Member u v w y → y ≡ z) →
          isInIm up z
        image u v w i j l z member unique = T.rec3 T.squash₁
          (λ { (f , p) (g , q) (h , r) → T.rec T.squash₁ (λ { ((s , t) , _) →
            T.rec T.squash₁ (λ { (x , m) → T.map
              (λ { (y , n) → y , unique _ (transport (λ e → Toda.Bracket.Member (p e) (q e) (r e) (fst up y)) n) })
              (lift-bracket f g h x m) })
              (Toda.Bracket.from-null-classes f g h
                (zero-below b c d k f g left (cong ∣_∣₂ (cong₂ _∘∙_ p q ∙ s)))
                (zero-below a b c k g h right (cong ∣_∣₂ (cong₂ _∘∙_ q r ∙ t)))) }) member })
          (realize c d k u i) (realize b c k v j) (realize a b k w l)

  abstract
    even : (r : ℕ) → By.Lift (double r)
    even r f g h x m = T.∣ x , Raise.even f g h r x m ∣₁

    odd : (r : ℕ) → By.Lift (suc (double r))
    odd r f g h x m = T.∣ Bottom.inv x ,
      subst (Raise.Br.Member f g h (suc (double r)))
        (sym (presinv (snd (outer a d (suc (double r)))) x)) (Raise.odd f g h r x m) ∣₁
