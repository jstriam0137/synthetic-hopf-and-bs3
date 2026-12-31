{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeInputs where

-- Evaluate the normalized pair on the tower, before comparing lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import StableTower using (T₁₂; x₃)
open import TwentyChosenGamma using (bottom; γ)
open import ThreeCellNormalized using (x)
open import ThreeCellLines using (bottom-class)
open import HopfWitnesses using (suspended)
open import KappaTowerFactor using (κ)
import KappaNuSquare
import StableTimeline
import TwentyMarkedGamma
import TwentyRelativeLift
import FourteenDepth
import KappaNuStable
open ST using (∣_∣₂)

module Over (t : T₁₂) (l : Bool) where
  open StableTimeline.Over t using (o₃; X₃; X₄; t₃; module B₀; module B₁; module B₂)
  open TwentyMarkedGamma.Over t using (value; down; Oriented; bottom-hit)
  open FourteenDepth.Over t KappaNuStable.odd using (f₃; f₄)
  open KappaNuSquare.Over t using () renaming (f₃ to f₃′; f₄ to f₄′)

  private
    c : isConnected 44 (typ X₃)
    c = fst (fst (snd (snd (x₃ t₃))))
    module R (b : Oriented) = TwentyRelativeLift.Over X₃ o₃ (fst b)

  Good : Oriented → Type₀
  Good b = R.At.Good b l

  module One (b : Oriented) where
    v = fst b
    mark = fst (snd b)
    private module U = R b

    abstract
      base : ∣ o₃ (5 , tt) ∘∙ v ∣₂ ≡ ∣ x ∣₂
      base = bottom-class (o₃ (5 , tt) ∘∙ v)
        (λ e → fst mark (cong ∣_∣₂ (sym (∘∙-assoc (o₃ (5 , tt)) v bottom)) ∙ e))

      bottom-value : fst f₃ ∣ v ∘∙ bottom ∣₂ ≡ κ
      bottom-value = cong ∣_∣₂ (sym
        (∘∙-assoc B₀.S.projection (B₁.S.projection ∘∙ B₂.S.projection) a
          ∙ cong (B₀.S.projection ∘∙_) (∘∙-assoc B₁.S.projection B₂.S.projection a)))
        ∙ bottom-hit v mark
        where
        a : S₊∙ 60 →∙ X₃
        a = v ∘∙ bottom

      evaluation : fst f₃′ (fst (π'∘∙Hom 65 v) γ) ≡ value v
      evaluation = ST.elim {B = λ z → fst f₃′ (fst (π'∘∙Hom 65 v) z)
        ≡ fst (π'∘∙Hom 65 (down ∘∙ v)) z}
        (λ _ → ST.isSetPathImplicit) (λ a → cong ∣_∣₂ (sym
          (∘∙-assoc down v a ∙ ∘∙-assoc B₀.S.projection (B₁.S.projection ∘∙ B₂.S.projection) (v ∘∙ a)
           ∙ cong (B₀.S.projection ∘∙_) (∘∙-assoc B₁.S.projection B₂.S.projection (v ∘∙ a))))) γ

    module Input = U.Given suspended base (snd mark)

    abstract
      exists : Good b → U.At.Output l
      exists = Input.For.lift l

  abstract
    choose : (b : Oriented) → T.∥ Σ[ i ∈ Bool ] R.At.Good b i ∥₁
    choose b = One.Input.choice b
