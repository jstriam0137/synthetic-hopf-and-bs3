{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuEpsilon where

-- Extend any f : S¹⁰ → S⁷ across Cη₁₀ by π₁₁S⁷ = 0.  In that cone
-- iε = 2Vν, and the extension takes V into π₁₅S⁷, of exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import StableStems.Vanishing using (fourth-stem)
open import LowProducts using (module StableRight; ν)
open import Epsilon using (ε; detect)
import EighthStem as Eight
import SevenAlgebra
import ConeMarked as M
open ST using (∣_∣₂)
open IsGroupHom
private
  module A = PointedArrow M.η₁₀
  S = S₊∙ 7
  C = M.Cη₁₀
  i = A.quotient
  G = π'Gr 17 S
  by-last = StableRight.precompose 3 10 M.ν₁₅ S

  module Over (f : S₊∙ 10 →∙ S) (p : f ∘∙ M.η₁₀ ≡ const∙ _ _) where
    D = A.specified-extension f p
    post = π'∘∙Hom 17 D
    abstract
      restrict : (x : π' 18 (S₊∙ 10)) → fst post (fst Eight.i₊ x) ≡ fst (π'∘∙Hom 17 f) x
      restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (sym (∘∙-assoc D i u) ∙ cong (_∘∙ u) (A.specified-extension-codomain f p))
      kills : (x : π' 15 C) → pos 2 ℤ[ G ]· fst post (ST.map (_∘∙ M.ν₁₅) x) ≡ 1π' 18
      kills = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          cong (pos 2 ℤ[ G ]·_) (cong ∣_∣₂ (sym (∘∙-assoc D v M.ν₁₅)))
          ∙ sym (homPresℤ· by-last ∣ D ∘∙ v ∣₂ (pos 2)) ∙ cong (fst by-last) (SevenAlgebra.source ∣ D ∘∙ v ∣₂)
          ∙ pres1 (snd by-last)
      result : fst (π'∘∙Hom 17 f) ε ≡ 1π' 18
      result = sym (restrict ε) ∙ cong (fst post) detect
         ∙ homPresℤ· post Eight.Cone.Vν (pos 2) ∙ kills Eight.Cone.V

abstract
  vanish : (f : S₊∙ 10 →∙ S₊∙ 7) → fst (π'∘∙Hom 17 f) ε ≡ 1π' 18
  vanish f = T.rec (ST.squash₂ _ _) (Over.result f) (Iso.fun ST.PathIdTrunc₀Iso
      (isContr→isProp (fourth-stem 1) ∣ f ∘∙ M.η₁₀ ∣₂ _))

  product : fst (π'∘∙Hom 17 (ν 2)) ε ≡ 1π' 18
  product = vanish (ν 2)
