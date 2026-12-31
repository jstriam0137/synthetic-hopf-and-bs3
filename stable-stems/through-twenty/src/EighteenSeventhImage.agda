{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenSeventhImage where

-- The image of π₂₅(S⁷) under any test map is 3-divisible
-- if it is 3-divisible on the image of π₂₄(J₂(S⁶)).

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import PrimaryVanishing using (Free)

private module SeventhCubicImage where
  -- Compare any homomorphism on πₙ₊₂(S⁷) with its restriction to
  -- J₂(S⁶). This uses the cubic James comparison through degree 27.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-suc)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupIso→GroupHom; GroupIso→GroupEquiv; invGroupIso; compGroupHom)
  open import StemSeven.JamesStage using () renaming (module Six to M)
  open import StemSeven.TorsionTransfer using (Comm)
  open import SevenFibreHopf using (module Adj)
  open import RelativeMultiple using (Killed)
  open import PeriodCharts using (along)
  open import FibreCohomology using (down)
  open import LoopDetection using (Mod)
  open import SeventhCubicInvariant using (James; Agreement; exists)
  open import SeventhCubicFibre using (Over)
  import SeventhCubicFibre as Bridge
  import JamesImageDivision
  import ScalarDivision

  private
    abstract
      bound : {X : Pointed₀} (r s : ℕ) → r + s ≡ 27 → Mod 3 X 27 → Mod 3 X s
      bound {X} zero s e a = subst (Mod 3 X) (sym e) a
      bound {X} (suc r) s e a A t = down A s (bound {X} r (suc s) (+-suc r s ∙ e) a A t)

  module At (t r : ℕ) (e : r + (4 + t) ≡ 27) where
    n = 4 + t
    module V = M.InDegree n using (adj; realize)
    G = π'Gr (suc n) (S₊∙ 7)
    module To {U : Group₀} (c : Comm U) (f : GroupHom G U) where
      module D = ScalarDivision.At U c 3 using (Has)
      Image = (x : fst (π'Gr n M.stage)) → D.Has (fst f (fst V.realize x))
      Test = (v : fst G) → D.Has (fst f v)

      module From (previous : Free 3 (π'Gr (3 + t) M.stage))
        (k a b : ℕ) (u : a · k ≡ suc (3 · b)) (target : Killed k (π'Gr (suc n) (S₊∙ 19)))
        (stage : Image) where
        private
          module A = Adj (S₊∙ 18) using (adj)
          g = compGroupHom (GroupIso→GroupHom V.adj) f

          module On (h : James) (q : Agreement h) (s : Over h) (w : Bridge.On.Base h q s) where
            module B = Bridge.On.By h q s w using (module F; module Q; j; same)
            module K = Bridge.At h q s using (covers; full)
            module I = JamesImageDivision.At.Via t 3 h B.j c g using (divide)

            abstract
              sphere : Test
              sphere x = subst D.Has (cong (fst f) (Iso.sec (fst V.adj) x))
                (I.divide (isConnectedSubtr 4 1 (K.covers (pt B.F.fib)))
                  (bound {B.Q.fib} r n e (K.full (pt B.F.fib))) (λ z t _ → previous z t)
                  k a b u (along k (GroupIso→GroupEquiv (invGroupIso (A.adj n))) target)
                  (λ v → subst D.Has (cong (fst g) (sym (B.same n v))) (stage v))
                  (Iso.inv (fst V.adj) x))

        abstract
          divide : Test
          divide x = T.rec T.squash₁ (λ { (h , q) → T.rec T.squash₁
            (λ { (s , w) → On.sphere h q s w x }) (Bridge.On.marked h q) }) exists

open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.TorsionTransfer using (Comm; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (ten-five; thirteen-seven)
open import MarkedSixth using (sixth-stem)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import SeventhJamesInputs using (cover)
open import TwelfthStable using (nonzero)
open import RelativeMultiple using (Divisible)
open import SeventhStageUpper using (module At; Z; X)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import OddSphereFiniteness using (module Odd)
import SeventeenCubic
import TwelfthUpperCharts
import WordTransfer
import WordTestTen
import SixJames
import SixthExtendedGap

private
  module A = All complete using (twenty-two-eleven)
  abstract
    lift-eleven : SixthExtendedGap.Cover
    lift-eleven = cover A.twenty-two-eleven (WordTransfer.On.By.transfer 6 9
      (WordTestTen.general 9 (inverse 9 2 5 1 refl)))

  module By (h : SixJames.James) (p : SixJames.Agreement h) where
    module V = SixthExtendedGap.On h p using (module Exact₂₂; twice)
    module Result = At (fifth-stem 0)
      (Chart.period 1 _ ten-five) (Chart.period 1 _ thirteen-seven)
      (Chart.period 1 _ (sixth-stem 9)) (Chart.period 1 _ (TwelfthUpperCharts.At.eleven nonzero))
      lift-eleven h V.twice V.Exact₂₂.exact

module Entry = SeventhCubicImage.At 19 4 refl using (module To; G)

abstract
  previous : Free 3 Z
  previous x t = T.rec (GroupStr.is-set (snd Z) _ _)
    (λ { (h , a) → By.Result.free h a (Odd.generated 1 16) SeventeenCubic.five x t })
    SixJames.extension

module To {G : Group₀} (c : Comm G) (f : GroupHom Entry.G G) where
  open Entry.To c f public using (Image; Test)
  abstract
    divide : Image → Test
    divide = λ h → Entry.To.From.divide c f previous 2 2 1 refl (Chart.period 1 _ (sixth-stem 11)) h
