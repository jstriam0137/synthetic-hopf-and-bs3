{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenEightLift where

-- The old E₈ kernel realizes the whole order-eight part of
-- π₂₈(S¹⁷). The next boundary is zero by the twelfth stem.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _^_; zero; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse; compose)
open import ThreeByThree using (send; Period)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Image)
open import BoundedSuspension using (Bounded)
open import OddSphereFiniteness using (module Odd)
open import EightLetterComparison using (James; Agreement; extension)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
import EighteenEightBound as Old
import TwelfthStable
import OctonionicSplitting
import BinaryProductBound
import BinaryEHPKernel
import BinaryJamesRange
import LoopCancellation
import FullBinaryBoundary
open IsGroupHom

A₇ = π'Gr 25 (S₊∙ 7)
A₈ = π'Gr 26 (S₊∙ 8)
A₉ = π'Gr 27 (S₊∙ 9)
c₇ = π'-comm 24 {A = S₊∙ 7}
c₈ = π'-comm 25 {A = S₊∙ 8}
E₈ = suspMapπ'Hom {A = S₊∙ 8} 26
private module P = BinaryProductBound.At c₈ c₇ (OctonionicSplitting.splitting 25)

abstract
  finite : Bounded A₈
  finite = T.map (λ { (n , t) → _ , P.finite 0 n
    (λ x → isContr→isProp (TwelfthStable.stable 1) _ _) t }) (Odd.bounded 2 18)

module On (h : James) (a : Agreement h) where
  open Old.On h a using (module J; module F; module M)
  c = isConnectedSubtr 4 19 F.C.stage-connectivity
  high = BinaryJamesRange.below J.G.fib 27 2 F.high
  private
    module N = BinaryJamesRange.At (S₊∙ 8) (S₊∙ 16) h J.j (λ _ → refl) 24 c high
      using (module Count; module L; d; i; previous)
    module Q = BinaryEHPKernel.At.On (S₊∙ 8) (S₊∙ 16) h J.j (λ _ → refl) 25 using (module With; H)
  module R = Q.With (LoopCancellation.For.cancel J.G.fib c 24 high) 0 0
    (λ x → isContr→isProp (TwelfthStable.stable 3) _ _)
  private
    abstract
      one : (n : ℕ) → Inverse 1 (2 ^ n)
      one zero = inverse 1 1 1 0 refl
      one (suc n) = compose (inverse 1 2 1 1 refl) (one n)

      exact : (x : fst A₉) → isInKer M.d (fst Q.H x)
      exact x = J.F.Im-A→B⊂Ker-B→fib 25 _ T.∣ fst (N.L.Source.down 26) x ,
        sym (Iso.ret (fst M.V.adj) _) ∣₁

  abstract
    mono : (r : ℕ) (x : fst A₈) → Period (2 ^ r) A₈ x → isInKer E₈ x → x ≡ 1π' 27
    mono r x t z = T.rec (ST.squash₂ _ _) (λ { (v , e) →
      cong fst (N.Count.monic finite r {x = x , t} {y = 1π' 27 , pres1 (snd N₀.scale)}
        (sym e ∙ cong (fst N.d) (isContr→isProp (TwelfthStable.stable 3) v (1π' 29))
          ∙ pres1 (snd N.d) ∙ sym (pres1 (snd N.i)))) }) (N.previous x z)
      where
      module N₀ = Torsion A₈ c₈ (2 ^ r)

  module With (lower : Lower {Old.A₈} 128 Old.c₈) (image : Image 16 Old.c₈ Old.E₈) where
    module Test = FullBinaryBoundary.At Old.c₈ Old.E₈ M.i (M.Count.monic Old.finite)
      (π'-comm 26 {A = S₊∙ 17}) M.d M.previous
      6 62 503 (All.eleven complete 4) refl (inverse 63 2 32 1 refl) 15 lower image using (detects)

    abstract
      hit : (r : ℕ) (x : fst A₉) → Period (2 ^ r) A₉ x → isInIm E₈ x
      hit r x u = R.descend r (one r) x
        (Test.detects r _ (send {n = 2 ^ r} Q.H x u) (exact x))
        T.∣ 1π' 27 , pres1 (snd E₈) ∙ sym u ∣₁

abstract
  mono : (r : ℕ) (x : fst A₈) → Period (2 ^ r) A₈ x → isInKer E₈ x → x ≡ 1π' 27
  mono r x t z = T.rec (ST.squash₂ _ _) (λ { (h , a) → On.mono h a r x t z }) extension

  lift : Lower {Old.A₈} 128 Old.c₈ → Image 16 Old.c₈ Old.E₈ →
    (r : ℕ) (x : fst A₉) → Period (2 ^ r) A₉ x → isInIm E₈ x
  lift lower image r x t = T.rec T.squash₁ (λ { (h , a) → On.With.hit h a lower image r x t }) extension
