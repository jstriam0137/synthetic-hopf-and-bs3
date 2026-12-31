{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaStarChoice where

-- A specified member of ⟨σ²,2,η⟩ and hence of ⟨σ,2σ,η⟩.
-- The left nullhomotopy comes from the signed interchange of σ with
-- itself. The right nullhomotopy disappears since σ²π₂ = 0.

open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)

private module SeventhSquareTrack where
  -- An explicit based nullhomotopy of twice the square at S⁴⁶,
  -- uniform in the representative of the seventh stem at S²².
  open import Cubical.Foundations.Prelude
  open import Cubical.HITs.Susp using (suspFun; suspFun∙; suspFunComp)
  open import Cubical.Homotopy.Group.Base using (∙Π; 1Π)
  open import SuspensionComposition using (S; raise; module Along)
  open import JoinInterchange using (normalize-many)
  import OddSquareTrack as T

  module At (f : S₊∙ 29 →∙ S₊∙ 22) where
    private
      u = fst (Along.ordinary 28 21 22 f)
      v = fst (Along.ordinary 28 21 29 f)
      module M = T.Square 28 21 f refl v u refl refl using (double)

    abstract
      twice : (x : S₊∙ 53 →∙ S₊∙ 46) (y : S₊∙ 60 →∙ S₊∙ 53) →
        x ≡ raise 28 21 24 f → y ≡ raise 28 21 31 f →
        ∙Π (x ∘∙ y) (x ∘∙ y) ≡ 1Π
      twice x y e d = M.double 1300 refl refl (x ∘∙ y)
        (cong suspFun∙ (suspFunComp u v) ∙ T.compose (suspFun u) (suspFun v)
          ∙ cong₂ _∘∙_ (normalize-many 28 21 24 f ∙ sym e) (normalize-many 28 21 31 f ∙ sym d))

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π'; ∙Π; 1Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (raise)
open import HopfWitnesses using (σ; σ₄₆; σ₅₃; η₆₀)
open import EtaStarStable using (X; InBracket)
import IndexedSuspensions as I

import TodaFirstFactor
import TodaIndeterminacy
import DoubledCone
import RaisedSecond
import KappaNuSphere
import EtaSuspensionBridge
import FifteenEtaSquare
import FourteenStable
open ST using (∣_∣₂)
open IsGroupHom

sq = σ₄₆ ∘∙ σ₅₃
module D = DoubledCone.LevelAt 58
module A = TodaFirstFactor.At σ₄₆ σ₅₃ D.two η₆₀
module B = TodaIndeterminacy.Spheres σ₄₆ (σ₅₃ ∘∙ D.two) η₆₀

private
  module E = GroupStr (snd (Stem.G 1 57))
  module R = RaisedSecond.At 56 using (module Vanishing; a)
  module S = Stem 15 using (stabilize)
  σ₂₂ = raise 14 7 14 σ
  η₅₉ = raise 3 2 56 η₃
  module Track = SeventhSquareTrack.At σ₂₂ using (twice)
  module Slide = D.At.Suspended σ₄₆ σ₅₃ η₆₀ η₅₉ refl using (slide)

  abstract
    upper : σ₄₆ ≡ raise 28 21 24 σ₂₂
    upper = I.Maps.unpack 52 45 σ₄₆ (raise 28 21 24 σ₂₂) (I.combine 14 7 14 24 σ)

    lower : σ₅₃ ≡ raise 28 21 31 σ₂₂
    lower = I.Maps.unpack 59 52 σ₅₃ (raise 28 21 31 σ₂₂) (I.combine 14 7 14 31 σ)

    eta : E._·_ ∣ η₆₀ ∣₂ ∣ η₆₀ ∣₂ ≡ E.1g
    eta = cong (∣ η₆₀ ∣₂ E.·_) (sym (E.·IdR ∣ η₆₀ ∣₂)) ∙ Chart.period 1 _ (first 57) ∣ η₆₀ ∣₂

    compare : η₆₀ ≡ R.a
    compare = I.Maps.unpack 60 59 η₆₀ R.a (I.combine 3 2 1 56 η₃)

    zero : ∣ sq ∘∙ R.a ∣₂ ≡ 1π' 61
    zero = cong (λ z → ∣ sq ∘∙ z ∣₂) (sym compare)
      ∙ cong (ST.map (_∘∙ η₆₀)) (sym KappaNuSphere.square)
      ∙ sym (EtaSuspensionBridge.at-stable FourteenStable.σ²)
      ∙ cong (fst (fst (S.stabilize 29))) FifteenEtaSquare.vanishes
      ∙ pres1 (snd (S.stabilize 29))

abstract
  double : ∙Π sq sq ≡ 1Π
  double = Track.twice σ₄₆ σ₅₃ upper lower

  left : A.L.LeftNull
  left = D.double sq ∙ double

  right : T.∥ A.L.RightNull ∥₁
  right = Iso.fun ST.PathIdTrunc₀Iso (Slide.slide ∙ eta)

private module Chosen = A.Fixed left right (λ v → R.Vanishing.zero sq zero ∣ v ∣₂)

η* : fst X
η* = Chosen.value

abstract
  smaller : A.L.Member η*
  smaller = Chosen.member

  member : InBracket η*
  member = subst (λ u → u) (sym (B.agree η*)) Chosen.larger
