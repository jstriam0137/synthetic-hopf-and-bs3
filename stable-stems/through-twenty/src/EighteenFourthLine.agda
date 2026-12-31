{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFourthLine where

-- The two Moore lifts, their doubles, and the remaining involution
-- exhaust the binary part on S³. Their quaternionic products with
-- the fifteen-stem chart give the lower family on S⁴.

import Cubical.HITs.PropositionalTruncation as T

private module EighteenThirdLower where
  -- Assemble the injections under a single truncation, so there is
  -- no need to specify a preferred representative of a Toda bracket.

  private module EighteenThirdPlane where
    -- The two last involutions of the chosen chart on S³ remain
    -- complementary to the long axis in the chart on S⁵.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Fin.Base using (fzero)
    open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import StemSeven.FourthStem using (q)
    open import UnstableClient using (quaternionic)
    open import OddSphereFiniteness using (module Odd)
    open import CyclicPlaneKernel using (plane)
    open import SplitKernel using (Klein)
    open import KleinByKlein using (Model)
    open import FourteenSevenEleven using (G₇; G₉; twenty-one-seven; twenty-three-nine)
    open import SeventeenFiveComparison using (A₄; B; E₄)
    open import SeventeenSixExact using (A₅)
    open import SeventeenSuspension using (G; E₃; E²)
    open import SeventeenThirdIntegral using (P)
    open import EighteenThirdInput using (module At)
    import SeventeenFive as Five
    import FiveJames
    import FiveFibre
    import EightFourComplement as Exchange
    open IsGroupHom

    module Given (a : GroupEquiv P G) where
      module A = At a
      Marked : GroupEquiv Model A₅ → Type₀
      Marked b = (x : fst Klein) →
        fst (fst b) (fst plane x) ≡ fst E² (fst A.lower (fst plane x))

      private
        module C = GroupStr (snd A₄)
        post = π'∘∙Hom 20 q
        dec = isFinSet→Discrete (Odd.finite 1 16)

        module Over (h : FiveFibre.James) (p : FiveFibre.Agreement h)
          (u : GroupEquiv G₇ (π'Gr 20 (S₊∙ 7))) (v : GroupEquiv G₉ B) where
          b = compGroupEquiv (GroupEquivDirProd u a) (quaternionic 19)
          module D = Five.At.At h p b v
          module V = D.V
          module Z = Exchange.At V.q Five.At.bound dec V.boundary V.cover

          abstract
            marked : Marked D.chart
            marked x = Z.plane x ∙ cong (fst E₄)
              (cong (C._· fst E₃ (fst A.lower (fst plane x)))
                (cong (fst post) (pres1 (snd u)) ∙ pres1 (snd post)) ∙ C.·IdL _)

      abstract
        exists : T.∥ Σ[ b ∈ GroupEquiv Model A₅ ] Marked b ∥₁
        exists = T.rec T.squash₁ (λ { (h , p) → T.map2 (λ u v →
          Five.At.At.chart h p (compGroupEquiv (GroupEquivDirProd u a) (quaternionic 19)) v ,
          Over.marked h p u v) twenty-one-seven twenty-three-nine }) FiveJames.extension

  open import Cubical.Foundations.Prelude hiding (lower; lift)
  open import EighteenThirdInput using (marked)
  open EighteenThirdPlane using (module Given)
  open import EighteenThirdLift using (Lower; module On)
  import EighteenThirdKernel as Kernel
  import ReflectingJamesReadout as James

  abstract
    lower : T.∥ Lower ∥₁
    lower = T.rec2 T.squash₁ (λ { (a , m) p → T.rec T.squash₁ (λ { (b , t) →
      On.lower James.james p a m (Kernel.On.With.mono James.james p a b t) })
      (Given.exists a) }) marked James.comparison

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Data.Sigma using (≃-×; ≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (send; Period)
open import FifteenThroughSeven using (G₇)
open import FifteenSevenLower using (B₇)
open import FifteenMiddle using (twenty-two-seven)
open import EighteenFourthBinaryImage using (A₄; c₄)
open import EighteenFourthExponent using (split; module Seven)
open import EighteenSixExact using (A₅; c₅)
open import EighteenThirdKernel using (G; c)
open import EighteenThirdLift using (module Bit)
open EighteenThirdLower using (lower)
open import FifteenBinaryAxes using (Z; all; eight)
open import KleinByKlein using (Model)
open import PlaneExtension using (exhaust)
open import BinaryBounds using (Upper)
import BinaryAscent

import EighteenThirdLift

module Four = Torsion A₄ c₄ 8
Whole = Z ⊕ Model
three-keys : Fin 16 ≃ fst Model
three-keys = compEquiv (invEquiv (factorEquiv {4} {4}))
  (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))
four-keys : Fin 1024 ≃ fst Whole
four-keys = compEquiv (invEquiv (factorEquiv {64} {16})) (≃-× all three-keys)

module With (a : GroupEquiv G₇ B₇) (b : EighteenThirdLift.Lower) where
  private
    module S = Seven a
    forget : GroupHom Bit.group G
    forget = fst , makeIsGroupHom (λ _ _ → refl)
    f = compGroupHom (fst b) forget
    enter = GroupHomDirProd S.binary f
    q = compGroupHom enter (GroupEquiv→GroupHom split)
    abstract
      period : (x : fst Whole) → Period 8 A₄ (fst q x)
      period (z , u) = send {n = 8} (GroupEquiv→GroupHom split) (fst S.binary z , fst f u)
        (≡-× (send {n = 8} S.binary z (eight z))
          (multiply G (fst f u) 2 4 ∙ cong (pos 2 ℤ[ G ]·_) (snd (fst (fst b) u)) ∙ rUnitℤ· G _))

  map : GroupHom Whole Four.group
  map = (λ x → fst q x , period x) , makeIsGroupHom (λ x y → kerGroup≡ Four.scale
    (IsGroupHom.pres· (snd q) x y))

  abstract
    mono : isMono map
    mono {x} {y} p = ≡-× (S.mono (cong fst t))
      (isInjective→isMono (fst b) (snd b) (kerGroup≡ Bit.scale (cong snd t)))
      where
      t : fst enter x ≡ fst enter y
      t = sym (retEq (fst split) (fst enter x)) ∙ cong (invEq (fst split)) (cong fst p)
        ∙ retEq (fst split) (fst enter y)

    chart : Upper {A₄} 1024 c₄ → GroupEquiv Whole Four.group
    chart u = exhaust four-keys (u 3) map (isMono→isInjective map mono)

abstract
  four : BinaryAscent.Lower {A₄} 1024 c₄
  four = T.map2 (λ a b → 3 , (λ i → fst (With.map a b) (fst four-keys i)) ,
    λ {i} {j} p → sym (retEq four-keys i) ∙ cong (invEq four-keys) (With.mono a b p)
      ∙ retEq four-keys j) twenty-two-seven lower

  third : Upper {G} 16 c → T.∥ GroupEquiv Model Bit.group ∥₁
  third u = T.map (λ { (f , p) → exhaust three-keys (u 2) f p }) lower

  fourth : Upper {A₄} 1024 c₄ → T.∥ GroupEquiv Whole Four.group ∥₁
  fourth u = T.map2 (λ a b → With.chart a b u) twenty-two-seven lower
