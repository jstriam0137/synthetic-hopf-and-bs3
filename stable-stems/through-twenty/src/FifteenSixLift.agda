{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSixLift where

-- The exceptional James fibre at S⁶ has only 3-torsion in degree
-- twenty. The double of every class of order dividing 64 on S⁷ therefore
-- admits an integral desuspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; invEquiv; idEquiv; compEquiv)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin using (factorEquiv; fone)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (inverse; two; module Torsion)
open import ThreeByThree using (send; Period)
open import SevenRestriction using (encode; u; letter; one)
open import FifteenSixExact using (A₆)
open import FifteenSixOdd using (c)
open import ChosenCharts using (C; _⊕_; module All)
open import SplitKernel using (Klein)
open import RimProjection using (complete)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import FiniteKernelLift using (Family)
open import FifteenBinaryAxes using (Z; Three; Odd; all; eight)
import FullKernelCover
import FifteenBinaryAxes
import JamesDifferential
import JamesCupLift
import SixthFibre
import SixthMooreTwenty as M
import SixthMooreInclusion
import NineClassification as N
import TenthComplete
import BinaryEHPKernel
open IsGroupHom

A₇ = π'Gr 21 (S₊∙ 7)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 20

private
  module Cup = JamesCupLift.At 4 using (Agreement; James; extension)
  F₂ = ℤGroup/ 2
  bit : (x : fst F₂) → Period 2 F₂ x
  bit = ℤ/2-elim {A = Period 2 F₂} refl refl
  abstract
    nine : (x : fst (Stem.G 9 2)) → Period 2 (Stem.G 9 2) x
    nine x = T.rec (ST.squash₂ _ _) (λ c →
      let v = invEq (fst c) x in
      cong (pos 2 ℤ[ Stem.G 9 2 ]·_) (sym (secEq (fst c) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom c) v
        (≡-× (bit (fst v)) (≡-× (bit (fst (snd v))) (bit (snd (snd v)))))) (N.classified 2)

  module At (h : Cup.James) (p : Cup.Agreement encode u h) where
    open SixthFibre.On h p using (module D; module G)
    module V = SixthMooreInclusion.At h p using (comparison)
    module J = BinaryEHPKernel.At.On (S₊∙ 6) (S₊∙ 12) h D.j (λ _ → refl) 19
      using (module With; H; NoTwo)
    K = π'Gr 19 G.fib
    abstract
      three : (x : fst K) → Period 3 K x
      three x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        T.rec (ST.squash₂ _ _) (λ { (a , s) → cong (pos 3 ℤ[ K ]·_) (sym s)
          ∙ send {n = 3} (π'∘∙Hom 19 v) a (M.period a) }) (post-surjective 19 v t x) }) V.comparison

      cancel : J.NoTwo
      cancel x q = sym (snd (two 1) K x (three x)) ∙ cong (pos 2 ℤ[ K ]·_) q ∙ rUnitℤ· K (pos 2)

    module B = J.With cancel 1 1 (Chart.period 5 (Stem.G 10 1) (TenthComplete.stable 1)) using (descend)
    abstract
      rise : (r : fst A₇) → Period 64 A₇ r → isInIm E₆ (pos 2 ℤ[ A₇ ]· r)
      rise r q = B.descend 5 (inverse 3 32 2 21 refl) (pos 2 ℤ[ A₇ ]· r)
        (homPresℤ· J.H r (pos 2) ∙ nine (fst J.H r))
        T.∣ 1π' 21 , pres1 (snd E₆) ∙ sym q ∙ multiply A₇ r 32 2 ∣₁

abstract
  rise : (r : fst A₇) → Period 64 A₇ r → isInIm E₆ (pos 2 ℤ[ A₇ ]· r)
  rise r q = T.rec T.squash₁ (λ { (h , p) → At.rise h p r q }) (Cup.extension encode one u letter)

module Four = Torsion A₆ c 4
K = Four.group
d : GroupHom K A₇
d = compGroupHom (fst , makeIsGroupHom (λ _ _ → refl)) E₆

-- Restriction to four-torsion does not change lifts of binary classes.
-- The finite order bound for the H₇ target then forces uniqueness.
module FromSeven (exp : (x : fst A₆) → Period 60 A₆ x)
  (e : GroupEquiv (Klein ⊕ ((C 8 ⊕ C 2) ⊕ Odd)) A₇)
  (few : (x : fst K) → ¬ Period 2 A₆ (fst x) → Bound 8 (fst K)) where
  private
    open FifteenBinaryAxes.At (C 8) e using (binary; mono)
    family : Family 64 (fst Z)
    family = fst all , λ {i} {j} q → sym (retEq all i) ∙ cong (invEq all) q ∙ retEq all j

    small : Bound 8 (fst (Stem.G 9 2))
    small = equivalence-bound (compEquiv (invEquiv (factorEquiv {2} {4}))
      (compEquiv (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))
        (fst (All.nine complete 2)))) (fin-bound 8)

    abstract
      adjust : (u : fst A₇) → Period 8 A₇ u → isInIm E₆ u → isInIm d u
      adjust u t = T.map (λ { (v , q) → (pos 7 ℤ[ A₆ ]· (pos 15 ℤ[ A₆ ]· v) ,
        send {n = 4} (Torsion.scale A₆ c 7) _ (sym (multiply A₆ v 4 15) ∙ exp v)) ,
        homPresℤ· E₆ _ (pos 7) ∙ cong (pos 7 ℤ[ A₇ ]·_)
          (homPresℤ· E₆ v (pos 15) ∙ cong (pos 15 ℤ[ A₇ ]·_) q)
        ∙ snd (inverse 8 15 7 13 refl) A₇ u t })

    v : fst Z
    v = fone , GroupStr.1g (snd Three)
    r = fst binary v
    y = pos 2 ℤ[ A₇ ]· r
    abstract
      period : Period 8 A₇ r
      period = send {n = 8} binary v (eight v)

      hit : isInIm d y
      hit = adjust y (sym (multiply A₇ r 8 2) ∙ multiply A₇ r 2 8
          ∙ cong (pos 2 ℤ[ A₇ ]·_) period ∙ rUnitℤ· A₇ (pos 2))
        (rise r (multiply A₇ r 8 8 ∙ cong (pos 8 ℤ[ A₇ ]·_) period ∙ rUnitℤ· A₇ (pos 8)))

      live : (x : fst K) → fst d x ≡ y → ¬ Period 2 A₆ (fst x)
      live x t z = snotz (cong (λ w → fst (fst w)) (mono {pos 4 ℤ[ Z ]· v}
        {GroupStr.1g (snd Z)} (homPresℤ· binary v (pos 4) ∙ multiply A₇ r 2 2
          ∙ cong (pos 2 ℤ[ A₇ ]·_) (sym t) ∙ send {n = 2} E₆ (fst x) z
          ∙ sym (pres1 (snd binary)))))

      size : Bound 8 (fst K)
      size = T.rec (isPropBound 8 (fst K)) (λ { (x , q) → few x (live x q) }) hit

    module Over (h : Cup.James) (p : Cup.Agreement encode u h) where
      open At h p using (module J; module B)
      f = compGroupHom binary J.H
      abstract
        cover : (a : fst Z) → isInKer f a → isInIm d (fst binary a)
        cover a t = adjust (fst binary a) order
          (B.descend 3 (inverse 3 8 2 5 refl) (fst binary a) t
            T.∣ 1π' 21 , pres1 (snd E₆) ∙ sym order ∣₁)
          where
          order : Period 8 A₇ (fst binary a)
          order = send {n = 8} binary a (eight a)

        inject : isInjective d
        inject x z = FullKernelCover.At.injective f binary mono 7 8 family
          (λ n a → small n (λ i → fst f (a i))) (fst d) (GroupStr.is-set (snd K)) size
          cover x _ (z ∙ sym (pres1 (snd d)))

  abstract
    injective : isInjective d
    injective = T.rec (isPropIsInjective d) (λ { (h , p) → Over.inject h p })
      (Cup.extension encode one u letter)

  private
    w = JamesDifferential.Mono.liftOnce d injective y hit

  generator : fst K
  generator = fst w

  abstract
    suspends : fst d generator ≡ pos 2 ℤ[ A₇ ]· r
    suspends = snd w

    large : ¬ Period 2 A₆ (fst generator)
    large = live generator suspends
