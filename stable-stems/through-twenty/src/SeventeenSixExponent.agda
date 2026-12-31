{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSixExponent where

-- The two incoming bounds combine to remove the 2-divisible error:
-- 2π₂₃(S⁶) desuspends, while 4π₂₃(S⁶) dies in the comparison.
-- Finite generation on S⁵ and absence of odd torsion there suffice.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import GeneratedFrames using (Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import RelativeMultiple using (Killed)

private module DyadicImageBound where
  -- Transfer an exponent estimate through a comparison with
  -- 2-divisible kernel. It suffices that a finitely generated
  -- source covers a fixed dyadic multiple of the target.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; _^_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  import OddScalar
  open IsGroupHom

  module At (V W : AbGroup ℓ-zero) {Y : Group₀}
    (f : AbGroupHom V W) (i : GroupHom (AbGroup→Group W) Y)
    (halve : (x : fst W) → isInKer i x →
      T.∥ Σ[ y ∈ fst W ] isInKer i y × (pos 2 ℤ[ AbGroup→Group W ]· y ≡ x) ∥₁)
    (j k : ℕ)
    (cover : (x : fst W) → isInIm f (pos (2 ^ j) ℤ[ AbGroup→Group W ]· x))
    (top : (x : fst W) → isInKer i (pos (2 ^ k) ℤ[ AbGroup→Group W ]· x)) where
    G = AbGroup→Group W
    private
      module A = GroupStr (snd G)
      m = 2 ^ j
      n = 2 ^ k
      g = compGroupHom f (Torsion.scale G (AbGroupStr.+Comm (snd W)) n)
      module I = OddScalar.Image W V g

      abstract
        divide : (r : ℕ) (x : fst W) → isInKer i x →
          T.∥ Σ[ y ∈ fst W ] isInKer i y × (pos (2 ^ r) ℤ[ G ]· y ≡ x) ∥₁
        divide zero x q = T.∣ x , q , A.·IdR x ∣₁
        divide (suc r) x q = T.rec T.squash₁ (λ { (v , t , p) → T.map
          (λ { (z , a , s) → z , a , multiply G z 2 (2 ^ r) ∙ cong (pos 2 ℤ[ G ]·_) s ∙ p })
          (divide r v t) }) (halve x q)

        covers : I.F.Covers {W = V} g
        covers x = T.rec T.squash₁ (λ { (v , t , p) → T.rec T.squash₁
          (λ { (w , _ , q) → T.map (λ { (y , r) → y ,
            cong (pos 2 ℤ[ G ]·_) (cong (pos n ℤ[ G ]·_) (r ∙ q))
            ∙ sym (multiply G v 2 n) ∙ p }) (cover w) })
          (divide j v t) }) (divide (suc k) _ (top (fst f x)))

    abstract
      bound : Generated V →
        ((b : ℕ) (x : fst V) → Period (suc (2 · b)) G (fst f x) → fst f x ≡ A.1g) →
        Killed (n · m) G
      bound gen odd x = T.rec2 (A.is-set _ _) (λ { (b , d) (y , p) →
        multiply G x n m ∙ cong (pos n ℤ[ G ]·_) (sym p)
          ∙ sym (homPresℤ· f y (pos n)) ∙ odd b _
            (cong (pos (suc (2 · b)) ℤ[ G ]·_) (homPresℤ· f y (pos n)) ∙ d y) })
        (I.bound gen covers) (cover x)

open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (two; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import SeventeenSixExact using (A₅; A₆; Y; E₅; H; module On)
open import SeventeenSixComparison using (A₇; E₆; Z; module Cup)
import SeventeenSixComparison as Comparison
import SevenRestriction as R
import SixJames

import DivisibleKernelImage
import TwelfthUpperCharts
import TwelfthStable
open IsGroupHom

c = π'-comm 20 {A = S₊∙ 5}
d = π'-comm 21 {A = S₊∙ 6}
V = Group→AbGroup A₅ c
W = Group→AbGroup A₆ d
Odd = (b : ℕ) (x : fst A₅) → Period (suc (2 · b)) A₅ x → x ≡ 1π' 22
module Twelve = TwelfthUpperCharts.At TwelfthStable.nonzero
high = Chart.period 1 Z Twelve.thirteen
low = Chart.period 1 Y Twelve.eleven

module Given (gen : Generated V) (odd : Odd) (seven : Killed 2 A₇) where
  private
    module A = GroupStr (snd A₆)
    abstract
      kernel : (x : fst A₅) → isInKer E₅ x → Period 2 A₅ x
      kernel x t = odd 1 _ (sym (multiply A₅ x 3 2) ∙ T.rec (S.squash₂ _ _)
        (λ { (h , p) → On.kernel h p x t }) SixJames.extension)

      odd-image : (b : ℕ) (x : fst A₅) → Period (suc (2 · b)) A₆ (fst E₅ x) → fst E₅ x ≡ A.1g
      odd-image b x t = sym (snd (two b) A₆ (fst E₅ x) t)
        ∙ cong (pos (suc b) ℤ[ A₆ ]·_) (sym (homPresℤ· E₅ x (pos 2))
          ∙ cong (fst E₅) (odd b _ (sym (homPresℤ· (Torsion.scale A₅ c 2) x (pos (suc (2 · b))))
            ∙ kernel _ (homPresℤ· E₅ x (pos (suc (2 · b))) ∙ t))) ∙ pres1 (snd E₅))
        ∙ rUnitℤ· A₆ _

      cover : (x : fst A₆) → isInIm E₅ (pos 2 ℤ[ A₆ ]· x)
      cover x = T.rec T.squash₁ (λ { (h , p) →
        On.exact h p _ (homPresℤ· (H h) x (pos 2) ∙ low _) }) SixJames.extension

  module At (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
    module J = Comparison.On h p
    module K = J.Given high
    private
      abstract
        top : (x : fst A₆) → isInKer J.i (pos 4 ℤ[ A₆ ]· x)
        top x = cong (fst J.i) (multiply A₆ x 2 2) ∙ K.twice (pos 2 ℤ[ A₆ ]· x)
          (homPresℤ· E₆ x (pos 2) ∙ seven _)
      module D = DyadicImageBound.At V W E₅ J.i J.divide 1 2 cover top
      module P = DivisibleKernelImage.At d J.i J.divide 1 3 (D.bound gen odd-image)

    abstract
      injective : isInjective J.i
      injective x t = sym (A.·IdR x) ∙ P.kernel x t
