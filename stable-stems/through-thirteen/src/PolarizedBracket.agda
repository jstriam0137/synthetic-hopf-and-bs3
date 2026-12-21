{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PolarizedBracket where

-- A specified integral member of ⟨α₁,α₂,3⟩. The first path is
-- geometric, the second is only known to exist. Its variation vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
open import HigherStems.ScalarComposition using (degree)
open import TerminalReadout using (G)
import TerminalReadout
import PolarizedContraction as Geom
import PolarizedLetters as L
open L public using (A; three; nonzero; marked)
open L.At Geom.d public using (B; killed; live; coordinate; chart)
module R = TerminalReadout.For A B three killed
open R public using (module V; independent; right)

private
  abstract
    outside : {W X Y Z : Pointed₀} (a : Z →∙ Z) (f : Y →∙ Z)
      (g : X →∙ Y) (b : W →∙ X) → f ∘∙ g ≡ const∙ _ _ →
      (a ∘∙ f) ∘∙ (g ∘∙ b) ≡ const∙ _ _
    outside a f g b p = ∘∙-assoc a f (g ∘∙ b)
      ∙ cong (a ∘∙_) (sym (∘∙-assoc f g b)
        ∙ cong (_∘∙ b) p ∙ ΣPathP (refl , sym (rUnit refl)))
      ∙ snd (post∘∙ _ a)

abstract
  left : V.LeftNull
  left = outside (degree 17 16) Geom.first Geom.second (degree 27 80) Geom.product

selected : fst G
selected = R.read left

abstract
  computes : (q : V.RightNull) → selected ≡ V.value (left , q)
  computes = R.computes left

  member : V.Member selected
  member = R.member left

candidate : V.Candidate
candidate = selected , member
