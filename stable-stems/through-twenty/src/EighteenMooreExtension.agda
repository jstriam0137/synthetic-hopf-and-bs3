{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenMooreExtension where

-- An extension over the mod-two Moore space followed by the
-- coextension of η halves the composite with η².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedCofiber using (module Adjunction; module On)
open import SuspensionComposition using (module Degree)
open import LowProducts using (η)
open import ThreeByThree using (Period)
import LowMooreAdjoint as Single
import MooreUnitPair as P
import MooreUnitAction as Action
import MooreEtaHalf as Half
open ST using (∣_∣₂)
open Adjunction

module Into (Y : Pointed₀) where
  A = π'Gr 32 Y
  G = π'Gr 34 Y
  Ext = up 22 P.M →∙ Y
  β = up∙ 22 (η 8 ∘∙ η 9)

  restrict : Ext → fst A
  restrict f = ∣ f ∘∙ up∙ 22 P.bottom ∣₂

  value : Ext → Half.Symbol.Right → fst G
  value f q = ∣ f ∘∙ up∙ 22 (Half.candidate q) ∣₂

  private
    module C = On.At P.degree 22 Y
    abstract
      switch : (q : Half.Symbol.Right) →
        up∙ 21 P.switch ∘∙ up∙ 21 (Half.candidate q) ≡ up∙ 21 (P.bottom ∘∙ (η 8 ∘∙ η 9))
      switch q = sym (up∙-composition 21 P.switch (Half.candidate q))
        ∙ cong (up∙ 21) (∘∙-assoc (P.bottom ∘∙ η 8) P.top (Half.candidate q)
          ∙ cong ((P.bottom ∘∙ η 8) ∘∙_) (Half.top q) ∙ ∘∙-assoc P.bottom (η 8) (η 9))

  abstract
    extend : (x : S₊∙ 33 →∙ Y) → Period 2 A ∣ x ∣₂ → C.Extension x
    extend x p = C.extend x (cong (fst (π'∘∙Hom 32 x))
      (Degree.preserves 10 22 P.degree (pos 2) P.Base.mark)
      ∙ homPresℤ· (π'∘∙Hom 32 x) ∣ idfun∙ _ ∣₂ (pos 2)
      ∙ cong (pos 2 ℤ[ A ]·_) (cong ∣_∣₂ (∘∙-idˡ x)) ∙ p)

    double : P.Shift → (f : Ext) (q : Half.Symbol.Right) →
      pos 2 ℤ[ G ]· value f q ≡ ST.map (_∘∙ β) (restrict f)
    double shift f q = Half.Into.double Y 33 f (up∙ 21 (Half.candidate q)) (up∙ 21 P.switch)
        (Action.shifted shift 21 (Single.down f))
      ∙ cong ∣_∣₂ (cong (f ∘∙_) (cong Single.s (switch q) ∙ up∙-composition 22 P.bottom (η 8 ∘∙ η 9))
        ∙ sym (∘∙-assoc f (up∙ 22 P.bottom) β))
