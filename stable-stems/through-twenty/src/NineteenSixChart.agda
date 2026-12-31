{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixChart where

-- The long axis is a binary lift of σ² along H₆. For the other
-- axis we suspend the order-eight class on S⁵. Its fourth multiple
-- survives E₆ whilst the sixteenth multiple of the first dies there.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DyadicScale using (doubles)
open import BinaryAscent using (Lower)
open import KernelLabels using (widen)
open import CyclicDyadicPair using (Independent)
open import NineteenSixExact using (A₅; A₆; c₅; c₆; E₅; H)
open import NineteenSixBound using (E₆)
open import NineteenSixKernel using (kernel)
open import NineteenSixOrder using (Long; Exponent)
open import NineteenLowUpper using (A₇; c₇)
open import NineteenSquareLine using (first)
import NineteenSixOrder as Order
import NineteenSixSaturation
import NineteenLowUpper
import DyadicPairAtLevel
import SixJames
open IsGroupHom

E² = compGroupHom E₅ E₆
Short : fst A₅ → Type₀
Short v = Period 8 A₅ v × (¬ Period 4 A₇ (fst E² v))
Six = Torsion.group A₆ c₆ 32
Model = C 32 ⊕ C 8

module From (e : GroupEquiv (C 8 ⊕ C 2) (Torsion.group A₇ c₇ 8)) (period : Exponent) where
  module Upper = NineteenLowUpper.From e period
  module Pair (x : fst A₆) (v : fst A₅) (u : Long x) (t : Short v) where
    private
      y = fst E₅ v
      abstract
        eight : Period 8 A₆ y
        eight = send {n = 8} E₅ v (fst t)
        killed : isInKer E₆ (pos 16 ℤ[ A₆ ]· x)
        killed = homPresℤ· E₆ x (pos 16) ∙ multiply A₇ (fst E₆ x) 2 8
          ∙ cong (pos 2 ℤ[ A₇ ]·_) (period 5 _ (send {n = 32} E₆ x (fst u))) ∙ rUnitℤ· A₇ (pos 2)
        basis : Independent A₆ 4 2 x y
        basis = (doubles A₆ 5 x ∙ fst u) , (doubles A₆ 3 y ∙ eight) ,
          (λ p → snd u (sym (doubles A₆ 4 x) ∙ p)) ,
          (λ p → snd t (send {n = 4} E₆ y (sym (doubles A₆ 2 y) ∙ p))) ,
          (λ p → snd t (sym (homPresℤ· E₆ y (pos 4))
            ∙ cong (fst E₆) (sym (doubles A₆ 2 y) ∙ sym p ∙ doubles A₆ 4 x) ∙ killed))
      module W = DyadicPairAtLevel.At 4 2 30 6 refl refl c₆ 5 (Upper.six kernel)
        x y (fst u) (widen A₆ 3 5 (2 , refl) y eight) basis
    open W public using (chart; second; exponent) renaming (first to initial)

  module With (mono : isInjective E₅) (low : Lower {A₅} 16 c₅) where
    module R = Order.From (NineteenSixSaturation.monic mono low Upper.seven) period
    module For (v : fst A₅) (t : Short v) where
      abstract
        marked : (h : SixJames.James) → SixJames.Agreement h →
          T.∥ Σ[ b ∈ GroupEquiv Model Six ]
             (fst (H h) (fst (fst (fst b) (fone , fzero))) ≡ first)
           × (fst (fst (fst b) (fzero , fone)) ≡ fst E₅ v) ∥₁
        marked h p = T.map (λ { (x , q , u) → Pair.chart x v u t ,
          cong (fst (H h)) (Pair.initial x v u t) ∙ q , Pair.second x v u t })
          (R.On.exists h p)

        chart : T.∥ GroupEquiv Model Six ∥₁
        chart = T.rec T.squash₁ (λ { (h , p) → T.map fst (marked h p) }) SixJames.extension

        exponent : (k : ℕ) (x : fst A₆) → Period (2 ^ k) A₆ x → Period 32 A₆ x
        exponent k y z = T.rec (S.squash₂ _ _) (λ { (h , p) → T.rec (S.squash₂ _ _)
          (λ { (x , _ , u) → Pair.exponent x v u t (y , T.∣ k , doubles A₆ k y ∙ z ∣₁) })
          (R.On.exists h p) }) SixJames.extension

    module Given (long : T.∥ Σ[ v ∈ fst A₅ ] Short v ∥₁) where
      abstract
        chart : T.∥ GroupEquiv Model Six ∥₁
        chart = T.rec T.squash₁ (λ { (v , t) → For.chart v t }) long

        period-six : (k : ℕ) (x : fst A₆) → Period (2 ^ k) A₆ x → Period 32 A₆ x
        period-six k x p = T.rec (S.squash₂ _ _) (λ { (v , t) → For.exponent v t k x p }) long
