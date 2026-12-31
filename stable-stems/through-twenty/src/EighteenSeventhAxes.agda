{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSeventhAxes where

-- The two relevant directions for the 3-primary image of π₂₅(S⁷)
-- are the bottom sphere S⁵ and a single seventh-stem rim value.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import RelativeMultiple using (Killed)
open import SphereImageCover using (Covered)

private module SixthRimAxis where
  -- In degree 23 all multiples by 32 on the fibre of S⁶ → J₂(S⁶)
  -- come from one map S¹⁶ → F. The map is determined up to a
  -- choice of lift of the bottom cell of the quotient by S¹¹.
  open import Cubical.Foundations.Pointed
  import Cubical.HITs.SetTruncation
  open import Cubical.Foundations.Equiv using (idEquiv)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (Susp^'; Susp∙)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
  open import HopfKernel.AttachmentKernel using (post-surjective)
  open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
  open import CofibrePowers using (Power; based; along; onto; module Cut)
  open import SixthRimBase using (module M; W; d; C; connected; high)
  open import ThreeByThree using (send; Period)
  import SphereImageCover as Axis
  import DesuspendPowers as B
  import JamesRimQuotient

  F = M.Q.fib
  V = π'Gr 22 F
  module R = JamesRimQuotient.At 4 using (Q; connected; quotient)

  private
    Y = Susp∙ (Susp^' 11 (typ W))
    f : S₊∙ 17 →∙ Y
    f = up 12 (fst d) , refl
    abstract
      raised : isConnectedFun 22 (fst f)
      raised = cf-up 12 10 _ connected

      cy : isConnected 2 (typ Y)
      cy = isConnectedSubtr 2 10 (c-up 12 0 (isConnectedZero (typ W)))

    module D = Cut 23 17 8 refl f (sphereConnected 17) (isConnectedFunSubtr 9 13 _ raised) using (lift)
    module H = Cut 22 11 13 refl M.rim (sphereConnected 11)
      (isConnectedFunSubtr 14 2 _ M.rim-connected) using (module E; h)
    module L = Cogap M.rim
    module Q = π'LES L.quotient

    abstract
      quotient-axis : Killed 16 (π'Gr 11 C) → Covered 22 15 16 R.Q
      quotient-axis p = Axis.At.desuspend R.Q 15 R.connected 22 15 (7 , refl) (14 , refl)
        (7 , refl) 16 (Axis.along 23 16 16 {X = Susp∙ (typ R.Q)} {Y = Y} R.quotient cy
          T.∣ f , D.lift 16 (along 23 16 (quotient 12 (fst d) (idEquiv _))
            (B.raise 12 9 11 16 {X = C} high (6 , refl)
              (based 11 16 {X = C} (isConnectedSubtr 2 9 high) p))) ∣₁)

      lift-axis : isContr (π' 15 (S₊∙ 11)) → isSurjective (Q.A→B 15)
      lift-axis z x = Q.Ker-B→fib⊂Im-A→B 14 x (unique _ _)
        where
        unique : isProp (fst (π'Gr 14 Q.fib))
        unique a b = T.rec2 (Cubical.HITs.SetTruncation.squash₂ _ _) (λ { (v , t) (w , u) →
          sym t ∙ cong (fst (π'∘∙Hom 14 L.cogap)) (isContr→isProp z v w) ∙ u }) (sur a) (sur b)
          where
          sur : isSurjective (π'∘∙Hom 14 L.cogap)
          sur = post-surjective 14 L.cogap (isConnectedFunSubtr 16 10 _
            (L.Connectivity.cogap-connected 11 15 (sphereConnected 11) M.rim-connected))

      kernel : Killed 2 (π'Gr 22 (S₊∙ 11)) → (x : fst V) → isInKer (Q.A→B 22) x → Period 2 V x
      kernel p x t = T.rec (Cubical.HITs.SetTruncation.squash₂ _ _)
        (λ { (v , e) → subst (Period 2 V) e (send {n = 2} H.h v (p v)) }) (H.E.kernel x t)

  abstract
    axis : Killed 16 (π'Gr 11 C) → isContr (π' 15 (S₊∙ 11)) →
      Killed 2 (π'Gr 22 (S₊∙ 11)) → Covered 22 15 32 F
    axis p z t = Axis.Pull.Via.pull L.quotient 21 15 2 (lift-axis z) (kernel t) 16 (quotient-axis p)

open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (inverse)
open import UnstableClient using (fourth-stem; fifth-stem; eleven-five; fourteen-seven)
open import PrimaryHeight using (cancel; powers)
open import PrimaryVanishing using (Free)
open import ThreeByThree using (send)
open import ThirteenJames using (module Ten; H₁₁; c₁₁)
open import ThirteenUpper using (twice₁₁; spans₁₁)
open import SixthStageBottom using (Cover; Span)
open import OddSphereFiniteness using (module Odd)
import SixthStageBottom as Bottom
import SeventhStageUpper as Prior
import SixthRimProjection

import SixthRimGap
import BoundedImageSequence
import UnstableInduction
import TwelfthUpperCharts
import TwelfthStable
import SixJames
import SixthHopfRange
import SeventeenCubic
import OddWordRange as W

private
  module A = UnstableInduction.At 3 using (G)
  module Q = Prior.Q
  module L = TwelfthUpperCharts.At TwelfthStable.nonzero
  u = inverse 3 2 2 1 refl

  abstract
    twelve : Killed 2 Q.B
    twelve = Chart.period 1 _ L.eleven

    cover : Cover
    cover x = let k , e = spans₁₁ x in Ten.exact _
      (homPresℤ· H₁₁ x (pos 2) ∙ cong (pos 2 ℤ[ Ten.Z ]·_) (sym e)
        ∙ powers Ten.Z (fst H₁₁ c₁₁) 2 k ∙ cong (pos k ℤ[ Ten.Z ]·_) (send {n = 2} H₁₁ c₁₁ twice₁₁)
        ∙ rUnitℤ· Ten.Z (pos k))

  module By (h : SixJames.James) (p : SixJames.Agreement h) where
    module V = SixthHopfRange.On h p
    module B = Bottom.At (fifth-stem 0) cover h V.twice V.exact₂₃
    module R = BoundedImageSequence.At 3 {V = A.G 17}
      Prior.E (SixthRimProjection.L.H h 21) V.Exact₂₂.exact (Odd.generated 1 16) using (free)

    abstract
      free : Free 3 Q.A
      free = R.free SeventeenCubic.five (λ x t → cancel {Q.B} 3 2 u x t (twelve x))

abstract
  bottom : Span
  bottom v = T.rec T.squash₁ (λ { (h , p) → By.B.bottom h p v }) SixJames.extension

  lower-six : Free 3 Q.A
  lower-six x t = T.rec (S.squash₂ _ _) (λ { (h , p) → By.free h p x t }) SixJames.extension

  axis : Covered 22 15 32 SixthRimAxis.F
  axis = SixthRimAxis.axis (SixthRimGap.At.gap (Chart.period 1 _ eleven-five)
    (Chart.period 119 _ fourteen-seven)
    (W.At.divides 6 2 15 tt (W.one (inverse 15 2 8 1 refl)))) (fourth-stem 5) twelve

  suspended : Cover
  suspended = cover
