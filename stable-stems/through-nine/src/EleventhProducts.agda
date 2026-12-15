{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhProducts where

-- The right-hand indeterminacy of ⟨σ₂,16,ν₂⟩ at S¹³. Of the two
-- generators of π₈ˢ only ν̄ can contribute, since ην₂ lies in π₄ˢ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StableStems.Range using (module Stem)
open import HopfProducts using (η₁₇)
import StemSeven.EtaPre as Pre
import EighthClassification as Eight
import HigherStems.HopfPrimary as Hopf
import HigherStems.FourthVanishing as Fourth
import HigherStems.Eleventh as Eleven

pre : GroupHom (Stem.G 8 3) (Stem.G 11 0)
pre = Pre.With.At.by Eleven.right (S₊∙ 13)

bar : fst (Stem.G 8 3)
bar = fst (fst (Stem.stabilize 8 3)) Eight.ν̄

product : fst (Stem.G 11 0)
product = fst pre bar

private
  open IsGroupHom
  module G = GroupStr (snd (Stem.G 11 0))
  chart = Eight.eighth-stem 3
  read = compGroupHom (GroupEquiv→GroupHom chart) pre

  -- Keep the Hopf representatives abstract during the three suspensions.
  abstract
    vanish : (f : S₊∙ 17 →∙ S₊∙ 10) (g : S₊∙ 18 →∙ S₊∙ 17) →
      fst pre (fst (fst (Stem.stabilize 8 3)) ST.∣ f ∘∙ g ∣₂) ≡ 1π' 24
    vanish f g = cong (fst pre) (Stem.on-representative 8 (f ∘∙ g) 3)
      ∙ cong ST.∣_∣₂ (cong (_∘∙ suspMap 22 Eleven.right)
        (cong (suspMap 19) (cong (suspMap 18) (suspend-composite-at 16 17 f g)
          ∙ suspend-composite-at 17 18 (suspMap 16 f) (suspMap 17 g))
        ∙ suspend-composite-at 18 19 f₂ g₂)
        ∙ ∘∙-assoc f₃ g₃ (suspMap 22 Eleven.right))
      ∙ cong (fst post) (Fourth.class-zero (g₃ ∘∙ suspMap 22 Eleven.right))
      ∙ pres1 (snd post)
      where
      f₂ : S₊∙ 19 →∙ S₊∙ 12
      f₂ = suspMap 17 (suspMap 16 f)
      g₂ : S₊∙ 20 →∙ S₊∙ 19
      g₂ = suspMap 18 (suspMap 17 g)
      f₃ : S₊∙ 20 →∙ S₊∙ 13
      f₃ = suspMap 18 f₂
      g₃ : S₊∙ 21 →∙ S₊∙ 20
      g₃ = suspMap 19 g₂
      post : GroupHom (Stem.G 4 14) (Stem.G 11 0)
      post = π'∘∙Hom 23 f₃

    first : fst read Eight.e₁ ≡ product
    first = cong (fst pre) (Eight.eighth-stem-at-first 3)

    second : fst read Eight.e₂ ≡ 1π' 24
    second = cong (fst pre) (Eight.eighth-stem-at-second 3) ∙ vanish (Hopf.σ 1) η₁₇

    cases : (a : fst Eight.Klein) → (fst read a ≡ 1π' 24) ⊎ (fst read a ≡ product)
    cases ((0 , _) , (0 , _)) = inl (pres1 (snd read))
    cases ((1 , _) , (0 , _)) = inr first
    cases ((0 , _) , (1 , _)) = inl second
    cases ((1 , _) , (1 , _)) = inr (pres· (snd read) Eight.e₁ Eight.e₂
      ∙ cong₂ G._·_ first second ∙ G.·IdR product)
    cases ((suc (suc _) , p) , _) = Empty.rec p
    cases (_ , (suc (suc _) , p)) = Empty.rec p

abstract
  alternatives : (x : fst (Stem.G 8 3)) → (fst pre x ≡ 1π' 24) ⊎ (fst pre x ≡ product)
  alternatives x = subst (λ y → (fst pre y ≡ 1π' 24) ⊎ (fst pre y ≡ product))
    (secEq (fst chart) x) (cases (invEq (fst chart) x))

  twice : pos 2 ℤ[ Stem.G 11 0 ]· product ≡ 1π' 24
  twice = cong (pos 2 ℤ[ Stem.G 11 0 ]·_) (sym first)
    ∙ sym (homPresℤ· read Eight.e₁ (pos 2)) ∙ pres1 (snd read)
