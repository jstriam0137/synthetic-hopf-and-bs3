{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdExtension where

-- Realize the degree-three Moore pair using a fixed positive
-- attaching map. Its bottom sphere reads as the specified class
-- obtained from the CP³ extension obstruction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
import StemSeven.ThirdWitness as W

d3 : S₊∙ 5 →∙ S₊∙ 5
d3 = pinchMultiple 3 (idfun∙ (S₊∙ 5))

degree : ST.∣ d3 ∣₂ ≡ pos 3 ℤ[ π'Gr 4 (S₊∙ 5) ]· ST.∣ idfun∙ _ ∣₂
degree = sym (pinchMultiple-class 4 3 (idfun∙ (S₊∙ 5)))

private
  module H = GroupStr (snd W.G)
  adj = botᵣIso {A = S₊∙ 2} 5

  abstract
    represent : (x : fst W.G) → T.∥ Σ[ g ∈ (S₊ 5 → L) ] Sphere.value 4 g ≡ x ∥₁
    represent = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.∣ fst (Iso.inv adj f) , Read.pointed 4 (Iso.inv adj f)
        ∙ cong ST.∣_∣₂ (Iso.sec adj f) ∣₁

    killed : (g : S₊ 5 → L) → Sphere.value 4 g ≡ W.element →
      Sphere.value 4 (g ∘ fst d3) ≡ 1π' 6
    killed g p = A.natural d3 ∙ cong (fst A.read) degree
      ∙ homPresℤ· A.read ST.∣ idfun∙ _ ∣₂ (pos 3)
      ∙ cong (pos 3 ℤ[ W.G ]·_) (sym (A.natural (idfun∙ _)) ∙ p) ∙ W.period
      where
      module A = Read.Along 4 (S₊∙ 5) g

  cone : (g : S₊ 5 → L) → ((z : S₊ 5) → g (fst d3 z) ≡ refl) → P.cofib (fst d3) → L
  cone g h (P.inl tt) = refl
  cone g h (P.inr x) = g x
  cone g h (P.push z i) = h z (~ i)

abstract
  extends : T.∥ Σ[ F ∈ (P.cofib (fst d3) → L) ] Sphere.value 4 (F ∘ P.inr) ≡ W.element ∥₁
  extends = T.rec T.squash₁ (λ { (g , p) →
    T.map (λ q → cone g (λ z → rUnit (g (fst d3 z)) ∙ q z) , p)
      (Sphere.to-null 4 (g ∘ fst d3) 1 (H.·IdR _ ∙ killed g p)) }) (represent W.element)
