{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenFifthImage where

-- The comparison J₂(S⁴) → fib(H₃) in the next dimension sends
-- the divisibility test on the bottom sphere to π₂₂(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom; GroupIso→GroupEquiv; GroupIso→GroupHom; invGroupIso)
open import StemSeven.JamesReading using (module M)
open import SevenFibreHopf using (module Adj)
open import SaturatedKernel using (DividesKernel)
open import PrimaryVanishing using (Free)
open import RelativeMultiple using (Killed; Divisible)
open import PeriodCharts using (along)
open import FibreCohomology using (down)
open import LoopDetection using (Mod)
open import FifthCubicInvariant using (James; Agreement; exists)
open import FifthCubicFibre using (Over)
open import SeventeenRimPassage using (p; module Read; module To)
import FifthCubicFibre as Cubic
import FifthCubicBridge as Bridge
import JamesImageDivision

H = π'Gr 23 (S₊∙ 7)
G = π'Gr 21 (S₊∙ 5)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 21
E₆ = suspMapπ'Hom {A = S₊∙ 6} 22
E² = compGroupHom E₅ E₆
c = π'-comm 22 {A = S₊∙ 7}
module R = To c E²
module B₀ = To (π'-comm 20 {A = S₊∙ 5}) idGroupHom using (module D; E; divide)
module D = R.D
Initial = (x : fst (π'Gr 20 (S₊∙ 4))) → B₀.D.Has (fst B₀.E x)
Test = (x : fst G) → D.Has (fst E² x)

module At (small : Killed 2 (π'Gr 21 (S₊∙ 13))) (low : Free 3 (π'Gr 19 M.stage))
  (ker : DividesKernel 3 p) (initial : Initial) where
  private
    module A = Adj (S₊∙ 12)
    r = GroupIso→GroupHom Read.adj
    module On (h : James) (a : Agreement h) (s : Over h) (e : Bridge.On.Base h a s) where
      module B = Bridge.On.By h a s e using (module F; module Q; j; same)
      module J₃ = Cubic.At h a s using (covers; full)
      module I = JamesImageDivision.At.Via 16 3 h B.j (π'-comm 20 {A = S₊∙ 5}) r using (divide)
      abstract
        through : Mod 3 B.Q.fib 20
        through A k = down A 20 (J₃.full (pt B.F.fib) A k)

        divide : Divisible 3 G
        divide x = subst B₀.D.Has (Iso.sec (fst Read.adj) x)
          (I.divide (isConnectedSubtr 4 1 (J₃.covers (pt B.F.fib))) through
            (λ z t _ → low z t) 2 2 1 refl (along 2 (GroupIso→GroupEquiv (invGroupIso (A.adj 20))) small)
            (λ v → subst B₀.D.Has (cong (fst r) (sym (B.same 20 v))) (B₀.divide ker initial v))
            (Iso.inv (fst Read.adj) x))

  abstract
    divide : Divisible 3 G
    divide x = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁ (λ { (s , e) →
      On.divide h a s e x }) (Bridge.On.marked h a) }) exists

    test : Test
    test = D.along E² divide
