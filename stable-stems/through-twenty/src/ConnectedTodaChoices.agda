{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConnectedTodaChoices where

-- Adjacent zero groups ensure that a mere member of a bracket
-- suffices for every set-valued construction on its presentations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂; ∥_∥₂)
open import NullComponents using (Null)
import NullComponents
import HigherStems.Toda as Toda

abstract
  same : {X Y : Pointed₀} (f : X →∙ Y) → isContr ∥ Susp∙ (typ X) →∙ Y ∥₂ →
    (p q : Null f) → T.∥ p ≡ q ∥₁
  same f t p q = Iso.fun ST.PathIdTrunc₀Iso
    (isContr→isProp (isOfHLevelRespectEquiv 0 (NullComponents.At.chart f ∣ p ∣₂) t)
      ∣ p ∣₂ ∣ q ∣₂)

module At {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B)
  (left : isContr ∥ Susp∙ (typ B) →∙ D ∥₂)
  (right : isContr ∥ Susp∙ (typ A) →∙ C ∥₂) where
  module P = Toda.Bracket f g h
  abstract
    use : {R : Type₀} → isSet R → {x : P.Classes} → P.Member x →
      ((c : P.Choices) → P.value c ≡ x → R) → R
    use set {x} t a = T.rec→Set set (λ z → a (fst z) (snd z)) coherent t
      where
      coherent : (z w : Σ[ c ∈ P.Choices ] P.value c ≡ x) → a (fst z) (snd z) ≡ a (fst w) (snd w)
      coherent ((l , r) , p) ((l' , r') , q) = T.rec2 (set _ _) (λ e d →
        cong (λ z → a (fst z) (snd z))
          (Σ≡Prop (λ c → ST.squash₂ (P.value c) x) (≡-× e d)))
        (same (f ∘∙ g) left l l') (same (g ∘∙ h) right r r')
