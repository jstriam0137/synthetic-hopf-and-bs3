{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.BoundedComparisonGeneratorLift where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)

module Into {A B C : AbGroup ℓ-zero} (incoming : AbGroupHom A B) (outgoing : AbGroupHom B C) where
  private
    module Bg = AbGroupStr (B .snd)
    module Cg = AbGroupStr (C .snd)
  Kernel = Group→AbGroup (kerGroup outgoing) (λ x y → kerGroup≡ outgoing (Bg.+Comm (x .fst) (y .fst)))
  module Using (section : AbGroupHom Kernel A)
    (covers : (z : Kernel .fst) → incoming .fst (section .fst z) ≡ z .fst) where
    module Closed {U : AbGroup ℓ-zero} (v : AbGroupHom U B)
      (closed : (x : U .fst) → outgoing .fst (v .fst x) ≡ Cg.0g) where
      private
        cycles : AbGroupHom U Kernel
        cycles .fst x = v .fst x , closed x
        cycles .snd = makeIsGroupHom λ x y → kerGroup≡ outgoing (IsGroupHom.pres· (v .snd) x y)
      preimage : AbGroupHom U A
      preimage = compGroupHom cycles section
      boundary : (x : U .fst) → incoming .fst (preimage .fst x) ≡ v .fst x
      boundary x = covers (cycles .fst x)

    -- The second bar boundary vanishes before making any selection of lifts.
    module Advance {U V W : AbGroup ℓ-zero} (d : AbGroupHom U V) (e : AbGroupHom V W)
      (squared : (x : U .fst) → e .fst (d .fst x) ≡ AbGroupStr.0g (W .snd))
      (f : AbGroupHom V B) (g : AbGroupHom W C)
      (square : (x : V .fst) → outgoing .fst (f .fst x) ≡ g .fst (e .fst x)) where
      private
        closed : (x : U .fst) → outgoing .fst (f .fst (d .fst x)) ≡ Cg.0g
        closed x = square (d .fst x) ∙ cong (g .fst) (squared x) ∙ IsGroupHom.pres1 (g .snd)
      open Closed (compGroupHom d f) closed public using (preimage; boundary)

    -- The induction invariant is the preceding homotopy identity on boundaries.
    module Homotopy {U V : AbGroup ℓ-zero} (d : AbGroupHom U V)
      (f g : AbGroupHom U B) (prior : AbGroupHom V B)
      (f' g' : AbGroupHom V C)
      (square-f : (x : U .fst) → outgoing .fst (f .fst x) ≡ f' .fst (d .fst x))
      (square-g : (x : U .fst) → outgoing .fst (g .fst x) ≡ g' .fst (d .fst x))
      (on-boundaries : (x : U .fst) → outgoing .fst (prior .fst (d .fst x))
        ≡ f' .fst (d .fst x) Cg.+ g' .fst (d .fst x))
      (two : (z : C .fst) → z Cg.+ z ≡ Cg.0g) where
      private
        sum = addGroupHom U B f g
        defect = addGroupHom U B sum (compGroupHom d prior)
        closed : (x : U .fst) → outgoing .fst (defect .fst x) ≡ Cg.0g
        closed x = IsGroupHom.pres· (outgoing .snd) (sum .fst x) (prior .fst (d .fst x))
          ∙ cong₂ Cg._+_ (IsGroupHom.pres· (outgoing .snd) (f .fst x) (g .fst x)
            ∙ cong₂ Cg._+_ (square-f x) (square-g x)) (on-boundaries x)
          ∙ two _
      open Closed defect closed public using (preimage; boundary)
      -- Rearrangement uses only exponent two in the current target group.
      identity : ((b : B .fst) → b Bg.+ b ≡ Bg.0g) → (x : U .fst) →
        incoming .fst (preimage .fst x) Bg.+ prior .fst (d .fst x) ≡ f .fst x Bg.+ g .fst x
      identity doubles x = cong (λ u → u Bg.+ v) (boundary x) ∙ sym (Bg.+Assoc (sum .fst x) v v)
        ∙ cong (Bg._+_ (sum .fst x)) (doubles v) ∙ Bg.+IdR _
        where v = prior .fst (d .fst x)
