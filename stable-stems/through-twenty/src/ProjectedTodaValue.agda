{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProjectedTodaValue where

-- The two components needed for an actual Toda value are the left
-- nullhomotopy and the image of the right one in the common target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import HigherStems.Toda as Toda
import HigherStems.TodaNullVariation as V
import AttainedNull
import ConnectedTodaChoices
open import NullComponents using (Null; module Push)
open ST using (∣_∣₂; ∥_∥₂)

abstract
  determined : {X Y : Pointed₀} (f : X →∙ Y) → isContr ∥ Susp∙ (typ X) →∙ Y ∥₂ →
    ∣ f ∣₂ ≡ ∣ const∙ X Y ∣₂ → ∥ Null f ∥₂
  determined f t e = T.rec→Set ST.squash₂ ∣_∣₂
    (λ p q → Iso.inv ST.PathIdTrunc₀Iso (ConnectedTodaChoices.same f t p q))
    (Iso.fun ST.PathIdTrunc₀Iso e)

module At {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module K = Toda.Bracket f g h
  module R = V.For f g h
  module P = AttainedNull.At {A} f
  module N = Push f (g ∘∙ h)

  abstract
    set : isSet K.Candidate
    set = isSetΣSndProp ST.squash₂ (λ _ → T.squash₁)

    choose : ∥ K.LeftNull ∥₂ → P.Origin (g ∘∙ h) → K.Candidate
    choose t o = ST.rec set (λ l → T.rec→Set set (value l) (same l) (snd o)) t
      where
      Paths : Type₀
      Paths = Σ[ p ∈ K.RightNull ] ∣ N.push p ∣₂ ≡ fst o
      value : K.LeftNull → Paths → K.Candidate
      value l (p , _) = K.value (l , p) , T.∣ (l , p) , refl ∣₁
      same : (l : K.LeftNull) (a b : Paths) → value l a ≡ value l b
      same l (p , u) (q , v) = Σ≡Prop (λ _ → T.squash₁)
        (R.right-variation l p q (N.kernel p q (u ∙ sym v)))
