{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianRightCycleVanishes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.SmashZero as Null
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart
import HopfInvariantOne.Continuation.CartesianRightLayerArrow as Arrow
import HopfInvariantOne.Continuation.CartesianRightIncidenceFactor as Factor
import HopfInvariantOne.Continuation.CartesianLoopIncidenceChart as Loop

private
  after-zero : ∀ {ℓ} (A : Pointed ℓ) {B C : Pointed ℓ} (v : B →∙ C) → v ∘∙ const∙ A B ≡ const∙ A C
  after-zero A v = constantPointed≡ (v ∘∙ const∙ A _) (funExt λ _ → v .snd)

module At {ℓ : Level} {Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl)
  {A B C′ C D : Type ℓ} (f : A → B) (h : C′ → C) (g : C → D)
  (u : Cart.At.X.tensor f h →∙ Z) where
  private
    module X = Cart.At f g
    module F = Factor.At.On E zero f h g u
    module I = Loop.At.Right E zero f g h u
    module R = Arrow.At f h g
    idf = idfun∙ (cofib∙ f)
    factoring₀ = sym I.square ∙ F.factor
    factoring : I.differential ≡ F.universal ∘∙ R.tensor
    factoring = sym (Iso.ret (X.mapping W) I.differential)
      ∙ cong (Iso.inv (X.mapping W)) (X.represents I.differential ∙ factoring₀ ∙ sym (X.represents (F.universal ∘∙ R.tensor)))
      ∙ Iso.ret (X.mapping W) (F.universal ∘∙ R.tensor)
  module On (S : Pointed ℓ) (y : S →∙ cofib∙ g)
    (cycle : R.differential ∘∙ y ≡ const∙ S _) where
    private
      arm : (R.from-susp ∘∙ R.differential) ∘∙ y ≡ const∙ S _
      arm = ∘∙-assoc R.from-susp R.differential y ∙ cong (R.from-susp ∘∙_) cycle ∙ after-zero S R.from-susp
      killed : R.tensor ∘∙ (idf ⋀→∙ y) ≡ const∙ _ _
      killed = cong (_∘∙ (idf ⋀→∙ y)) R.factors
        ∙ sym (⋀→∙-comp idf idf y (R.from-susp ∘∙ R.differential))
        ∙ cong₂ _⋀→∙_ (∘∙-idʳ idf) arm ∙ Null.zero-right-raw _ _ idf
    abstract
      vanishes : I.differential ∘∙ (idf ⋀→∙ y) ≡ const∙ _ W
      vanishes = cong (_∘∙ (idf ⋀→∙ y)) factoring ∙ ∘∙-assoc F.universal R.tensor (idf ⋀→∙ y)
        ∙ cong (F.universal ∘∙_) killed ∙ after-zero _ F.universal
