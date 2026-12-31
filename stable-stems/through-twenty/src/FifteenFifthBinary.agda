{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFifthBinary where

-- The two axes are the double suspension of the involution on S³
-- and a class in ⟨σ‴,2,8σ₂⟩. The latter is detected by H₅.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _^_)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import PrimeTransfer using (Reduced)
open import FiveFibre using (James; Agreement)
open import KleinKernel using (Klein)
open import FifteenFifthInclusion using (A₅; A₉; H; a; period; nonzero; module On)
open import FifteenFifthBracket using (Mark; Witness; exists)
import FifteenFifthHopf as Hopf
import FiveJames
import BinaryPlane

c = π'-comm 18 {A = S₊∙ 5}
module Primary = Torsion A₅ c 2

module At (w : Witness) where
  y = fst w
  py = fst (snd w)
  marked : Mark y
  marked = fst (snd (snd w))

  module Read (h : James) (p : Agreement h) where
    module J = On h p
    module I = Hopf.On h p
    live = snd (snd (snd w)) h p

    abstract
      hopf : fst (H h) y ≡ Hopf.q
      hopf = T.rec (GroupStr.is-set (snd A₉) _ _)
        (Sum.rec (λ r → Empty.rec (live r)) (λ r → r)) (I.cases 1 y py)

      image : (k : ℕ) (x : fst A₅) → Period (2 ^ k) A₅ x →
        T.∥ isInKer (H h) x ⊎ (fst (H h) x ≡ fst (H h) y) ∥₁
      image k x t = T.map (Sum.map (λ r → r) (_∙ sym hopf)) (I.cases k x t)

    private
      abstract
        four : (x : fst A₅) → Period 2 A₅ x → Period 4 A₅ x
        four x t = multiply A₅ x 2 2 ∙ cong (pos 2 ℤ[ A₅ ]·_) t ∙ rUnitℤ· A₅ (pos 2)

      module Line (k : ℕ) (u : Period (2 ^ k) A₅ a) (v : Period (2 ^ k) A₅ y) =
        BinaryPlane.At c (H h) a y period py nonzero live J.killed
          (2 ^ k) u v (J.cases k) (image k)
      module K = Line 1 period py using (chart; first; second)
      module P = Line 2 (four a period) (four y py) using (exponent)

    chart : GroupEquiv Klein Primary.group
    chart = K.chart

    abstract
      first : fst (fst (fst chart) (fone , fzero)) ≡ a
      first = K.first

      second : fst (fst (fst chart) (fzero , fone)) ≡ y
      second = K.second

      reduced : Reduced 2 A₅
      reduced x t = P.exponent x (multiply A₅ x 2 2 ∙ t)

abstract
  chart : T.∥ GroupEquiv Klein Primary.group ∥₁
  chart = T.rec T.squash₁ (λ w → T.map (λ { (h , p) → At.Read.chart w h p }) FiveJames.extension) exists

  reduced : Reduced 2 A₅
  reduced x t = T.rec2 (GroupStr.is-set (snd A₅) _ _)
    (λ { w (h , p) → At.Read.reduced w h p x t }) exists FiveJames.extension
