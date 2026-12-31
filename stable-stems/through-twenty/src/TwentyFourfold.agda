{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyFourfold where

-- A fourfold representative for g. We first choose a null value
-- in the bracket ⟨v,2,η⟩ in stage three. Its extension on the
-- three-cell complex can then be applied to a coextension of ν.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import BinaryTowerLES using (V; module SphereDouble)
open import StableTower
open import HopfWitnesses using (η₆₀; suspended)
open import NuStarNu using (ν₆₂; nu63)
open import MooreEtaCone using (two; module C)
import MooreEtaNuReading
import MooreEtaNuCone
import TodaPreimage
import TodaPostcomposition
import Toda
import StableTimeline
import EtaStarChoice
import FourteenMooreAxes
import RhoEtaReading
import LiftRepresentatives
import AdamsDoubleReadout as Read
open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t using (t₄; X₃; o₃; module B₃; module C₃; X₄; o₄; module R₄′; h₁)
  open FourteenMooreAxes.Over t using (Early; both)
  open RhoEtaReading.Over t using (pre; onto)
  module H = GroupStr (snd (V 61 X₃))
  module K = MooreEtaNuCone.At η₆₀ ν₆₂
  a₄ = ∣ o₄ (8 , tt) ∣₂
  Hit = Read.At.Hit 64 X₄ a₄
  module Given (s : Early) where
    u = fst s
    module J = Toda.Triple u two η₆₀ using (InBracket; Left; Right; extension; value)
    module W = TodaPostcomposition.Along u (idfun∙ (S₊∙ 60)) u (∘∙-idˡ u) two η₆₀ using (same)
    abstract
      left : T.∥ J.Left ∥₁
      left = Iso.fun ST.PathIdTrunc₀Iso
        (cong ∣_∣₂ (SphereDouble.double 58 u) ∙ snd (snd s))

      adjust : (l : J.Left) (r : J.Right) → J.InBracket (1π' 62)
      adjust l r = T.rec T.squash₁ (λ a → change (fst a) (snd a)) (onto (H.inv x))
        where
        x : π' 62 X₃
        x = J.value l r
        change : (y : π' 61 X₃) → fst pre y ≡ H.inv x → J.InBracket (1π' 62)
        change = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          λ y e → subst J.InBracket (cong (H._· x) e ∙ H.·InvL x)
            (TodaPreimage.At.shift u two η₆₀ l r y)

      zero : J.InBracket (1π' 62)
      zero = T.rec2 T.squash₁ adjust left EtaStarChoice.right

    module Outer (l : J.Left) (r : J.Right) where
      module R = MooreEtaNuReading.On η₆₀ ν₆₂ r
      module U = R.M.U
      w = J.extension l
      module B = Toda.Triple w U.c ν₆₂

      abstract
        extend : J.value l r ≡ 1π' 62 → T.∥ B.Left ∥₁
        extend e = Iso.fun ST.PathIdTrunc₀Iso (cong ∣_∣₂ (cong (w ∘∙_) (sym (W.same r))) ∙ e)

        read : (p : B.Left) (q : R.M.Right) → Hit
        read p q = T.rec T.squash₁ (λ { (v , e) → T.map
          (λ { ((y , a) , _) → y ,
            R.Given.reads o₃ b suspended nu63 (o₄ (8 , tt)) (R₄′.incidence (snd t₄) (8 , tt)) q y a
              (subst (λ z → Read.At.Reads 58 z ∣ o₃ (5 , tt) ∣₂)
                (sym restrict) (fst (snd s))) })
          (LiftRepresentatives.Along.realize 65 B₃.S.projection z v e) }) (C₃.all 65 tt ∣ z ∣₂)
          where
          b : U.A.Cofiber →∙ X₃
          b = B.extension p
          z : S₊∙ 66 →∙ X₃
          z = b ∘∙ R.M.coextension q
          restrict : (b ∘∙ U.A.quotient) ∘∙ C.quotient ≡ u
          restrict = cong (_∘∙ C.quotient) (U.A.specified-extension-codomain w p)
            ∙ C.specified-extension-codomain u l

        obtain : J.value l r ≡ 1π' 62 → Hit
        obtain e = T.rec2 T.squash₁ read (extend e) R.M.right

    abstract
      hit : Hit
      hit = T.rec T.squash₁ (λ { (l , r , e) → Outer.obtain l r e }) zero

  abstract
    hit : Hit
    hit = T.rec T.squash₁ (λ s → Given.hit (fst s)) both
