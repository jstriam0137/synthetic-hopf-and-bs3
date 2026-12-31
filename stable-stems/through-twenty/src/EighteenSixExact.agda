{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSixExact where

-- Surjectivity of the degree-23 comparison already suffices for
-- exactness at S⁶. The preceding calculation supplies that degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import ChosenCharts using (C; _⊕_)
open import ThirteenUpperCharts using (twenty-four-eleven)
open import PeriodCharts using (period; along; both)
open import RelativeMultiple using (Killed)
open import SixHopfParity using (module L)
open import SixFibreDetection using (detect)
open import OddSphereFiniteness using (module Odd)
open import BoundedSuspension using (Bounded)
import CyclicKernelMultiple
import SeventeenSixExact
import SixJames
open IsGroupHom

A₅ = π'Gr 22 (S₊∙ 5)
A₆ = π'Gr 23 (S₊∙ 6)
Y = π'Gr 23 (S₊∙ 11)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 22
c₅ = π'-comm 21 {A = S₊∙ 5}
c₆ = π'-comm 22 {A = S₊∙ 6}
H : SixJames.James → GroupHom A₆ Y
H h = L.H h 22

abstract
  six : Killed 6 Y
  six = along 6 twenty-four-eleven
    (both {C 2 ⊕ C 3} {C 2} 6 (both {C 2} {C 3} 6 (period 1 3) (period 2 2)) (period 1 3))

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  module J = SeventeenSixExact.On h p
  module U = L.With h J.D.j (λ _ → refl) 22
  module A = L.Source 22
  module B = L.Target 22
  open U public using (annihilate)

  abstract
    onto : isSurjective U.include
    onto x = J.G.Ker-B→fib⊂Im-A→B 21 x (isContr→isProp
      (detect 21 J.G.fib (isConnectedSubtr 3 6 J.D.second) J.acyclic) _ _)

    exact : (x : fst A₆) → isInKer (H h) x → isInIm E₅ x
    exact x q = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , r) → u , U.square u ∙ cong (fst A.up) (cong (fst U.project) r ∙ t)
        ∙ Iso.sec (fst A.adj) x }) (onto v) })
      (J.F.Ker-A→B⊂Im-fib→A 22 (fst A.down x)
        (sym (Iso.ret (fst B.adj) _) ∙ cong (fst B.down) q ∙ pres1 (snd B.down)))

abstract
  finite : Bounded A₆
  finite = T.map2 (λ { (h , p) (n , t) → 5 + n · 6 ,
    CyclicKernelMultiple.extension E₅ (H h) (On.exact h p) (suc n) 6 t six })
    SixJames.extension (Odd.bounded 1 17)
