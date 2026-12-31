{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeVariation where

-- The first three rows are unique. In degrees 60,61 and 63
-- the only possible changes are m, Sq¹m, and the plane spanned
-- by Sq³m and the integral coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+ˡ)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import StableProfiles using (P2; P3; R3)
open import TwentyRelativeDomain
open import TwentyRelativeEvaluation using (module L)
import TwentyRelativeStage as Stage
import TwentyRelativeRestriction as Base
import AdamsContraction as Chain'
import BinarySubspace as Sub
open IsGroupHom

import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import BinaryJoinedLines as Join
import BinaryLineKernel as Line
import TwentyRelativeCoordinates as Read
import TwentyRelativeLow as Low
open ST using (∣_∣₂)

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32) where
  module A = Stage.At l X o ready presented using (Realization)
  module C = On l X o using (next; B; projection)
  module B = Base.Over l X o ready presented using (bottom; middle; end)
  module Z = Read.Over l X o ready presented using (bottom; middle; top; integral; m; t)
  module G = Low.Over l X o ready presented using (module Small)
  Y = C.next
  module D (u : ℕ) (h : u ≤ 22) = Stage.At.W.R l X o ready presented (42 + u)
    (≤-trans (≤-+ˡ {k = 1} (≤-+ˡ {k = 42} h)) (19 , refl))
  module L₀ = D 4 (18 , refl) using (δ; mono)
  module L₁ = D 11 (11 , refl) using (δ; mono)
  module L₂ = D 13 (9 , refl) using (δ; mono)

  module U₃ = Line.At (H Y 60) (At.red-two Y 60) ∣ Z.m ∣₂
  module U₄ = Line.At (H Y 61) (At.red-two Y 61) (SqRed⁺ 60 1 ∣ Z.m ∣₂)
  module U₅ = Join.At.Plane (H Y 63) (At.red-two Y 63) (SqRed⁺ 60 3 ∣ Z.m ∣₂) ∣ Z.t ∣₂

  private
    module V₃ = AbGroupStr (snd (H Y 60))
    module V₄ = AbGroupStr (snd (H Y 61))
    module V₅ = AbGroupStr (snd (H Y 63))
    module Steps (u : ℕ) (h : u ≤ 22) where
      d = 42 + u
      module Δ = D u h using (δ; module D; module High; boundary)
      private module P₀ = AbGroupStr (snd (H Y d))
      abstract
        same : (f g : fst (H Y d)) → fst Δ.δ f ≡ fst Δ.δ g →
          isInIm (coHomHom∙ {G = ℤ/2} d C.projection) (f P₀.+ g)
        same f g e = Δ.D.kernel-connecting-image-restriction (f P₀.+ g)
          (sym (Δ.boundary (f P₀.+ g)) ∙ cong Δ.High.pull step ∙ pres1 (snd Δ.High.iso))
          where
          step : isInKer Δ.δ (f P₀.+ g)
          step = pres· (snd Δ.δ) f g ∙ cong (AbGroupStr._+_ (snd (H L.L (1 + d))) (fst Δ.δ f)) (sym e)
            ∙ At.red-two L.L (1 + d) (fst Δ.δ f)

  module AtPair (v w : A.Realization) where
    private
      a b : (i : Stage.M.Idx) → fst (H Y (1 + Stage.M.m i))
      a = λ i → ∣ fst (v i) ∣₂
      b = λ i → ∣ fst (w i) ∣₂
      diff₃ = a (3 , tt) V₃.+ b (3 , tt)
      diff₄ = a (4 , tt) V₄.+ b (4 , tt)
      diff₅ = a (5 , tt) V₅.+ b (5 , tt)
    abstract
      row0 : ∣ fst (v (0 , tt)) ∣₂ ≡ ∣ fst (w (0 , tt)) ∣₂
      row0 = isInjective→isMono L₀.δ (L₀.mono (G.Small.sur 3 (12 , refl) (29 , refl) (16 , refl) (38 , refl)))
        {x = ∣ fst (v (0 , tt)) ∣₂} {y = ∣ fst (w (0 , tt)) ∣₂} (snd (v (0 , tt)) ∙ sym (snd (w (0 , tt))))

      row1 : ∣ fst (v (1 , tt)) ∣₂ ≡ ∣ fst (w (1 , tt)) ∣₂
      row1 = isInjective→isMono L₁.δ (L₁.mono (G.Small.sur 10 (5 , refl) (22 , refl) (9 , refl) (31 , refl)))
        {x = ∣ fst (v (1 , tt)) ∣₂} {y = ∣ fst (w (1 , tt)) ∣₂} (snd (v (1 , tt)) ∙ sym (snd (w (1 , tt))))

      row2 : ∣ fst (v (2 , tt)) ∣₂ ≡ ∣ fst (w (2 , tt)) ∣₂
      row2 = isInjective→isMono L₂.δ (L₂.mono (G.Small.sur 12 (3 , refl) (20 , refl) (7 , refl) (29 , refl)))
        {x = ∣ fst (v (2 , tt)) ∣₂} {y = ∣ fst (w (2 , tt)) ∣₂} (snd (v (2 , tt)) ∙ sym (snd (w (2 , tt))))

      row3 : Sub.has U₃.line diff₃
      row3 = T.rec T.squash₁ (λ { (z , p) → subst (Sub.has U₃.line) p
        (B.bottom U₃.line (subst (Sub.has U₃.line) (sym Z.bottom) U₃.on) z) })
        (Steps.same 18 (4 , refl) (a (3 , tt)) (b (3 , tt)) (snd (v (3 , tt)) ∙ sym (snd (w (3 , tt)))))

      row4 : Sub.has U₄.line diff₄
      row4 = T.rec T.squash₁ (λ { (z , p) → subst (Sub.has U₄.line) p
        (B.middle U₄.line (subst (Sub.has U₄.line) (sym Z.middle) U₄.on) z) })
        (Steps.same 19 (3 , refl) (a (4 , tt)) (b (4 , tt)) (snd (v (4 , tt)) ∙ sym (snd (w (4 , tt)))))

      row5 : Sub.has U₅.plane diff₅
      row5 = T.rec T.squash₁ (λ { (z , p) → subst (Sub.has U₅.plane) p
        (B.end U₅.plane (subst (Sub.has U₅.plane) (sym Z.top) U₅.first)
          (subst (Sub.has U₅.plane) (sym Z.integral) U₅.last) z) })
        (Steps.same 21 (1 , refl) (a (5 , tt)) (b (5 , tt)) (snd (v (5 , tt)) ∙ sym (snd (w (5 , tt)))))
