{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangLift where

-- α has coordinates (-6ν,η²) and β has coordinates (0,6ν).
-- Defining homotopies disappear because the two projections jointly
-- detect both classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (target-degree; pinchMultiple; pinchMultiple-class)
open import LowProducts using (η; ν; η³≡12ν)
open import MuProduct using (module Triple)
open import HopfLiftDesuspension using (suspend-composite-at)
open import NinthStemCandidate using (middle)
open import MooreEtaCell using (η₁₂)
open import ChangPair using (module At)
import ChangDetection as D
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open IsGroupHom


module For (n : ℕ) where
  open At n
  H = π'Gr n (S₊∙ 13)
  G = π'Gr n (S₊∙ 12)
  t = π'∘∙Hom n η₁₂
  d = π'∘∙Hom n middle
  project₁ = suspMapπ'Hom {A = S₊∙ 12} n
  project₂ = suspMapπ'Hom {A = S₊∙ 13} n
  module X = GroupStr (snd B)

  Output : fst H → fst G → Type₀
  Output h g = Σ[ z ∈ fst A ] (fst mid z ≡ X.inv (fst project₁ g)) × (fst top z ≡ fst project₂ h)

  module With (joint : (x y : fst A) → fst mid x ≡ fst mid y → fst top x ≡ fst top y → x ≡ y) where
    abstract
      unique : (h : fst H) (g : fst G) → isProp (Output h g)
      unique h g (x , a , b) (y , c , d) = Σ≡Prop (λ _ → isProp× (ST.squash₂ _ _) (ST.squash₂ _ _))
        (joint x y (a ∙ sym c) (b ∙ sym d))

      choose : (h : fst H) (g : fst G) → fst t h ≡ fst d g → Output h g
      choose = ST.elim2 (λ h g → isProp→isSet (isPropΠ λ _ → unique h g)) λ h g e →
        T.rec (unique ∣ h ∣₂ ∣ g ∣₂) (λ p → ∣ Fill.lift h g p ∣₂ , Fill.first h g p , Fill.second h g p)
          (Iso.fun ST.PathIdTrunc₀Iso e)

module Four = For 14
module Five = For 15
module A = Four.With D.Four.joint
module B = Five.With D.Five.joint
