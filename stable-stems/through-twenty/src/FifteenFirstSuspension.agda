{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFirstSuspension where

-- The suspension out of S² kills the entire fifteenth diagonal.
-- On the involution factor off the last ν, then apply the triple
-- suspension vanishing. Every remaining element is a double.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import StemSeven.EtaPre using (module With)

private module TwelfthThirdProducts where
  -- π₁₅(S³) annihilates every triple suspension from π₁₅(S¹²).
  -- Each left factor already factors through the triple suspension
  -- of a map on S³. Reassociate and apply the double suspension zero.
  import Cubical.Foundations.HLevels
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import PrimaryFactor using (d)
  import TwelfthBottom
  import TwelfthFiveChart
  import SeventhDetection as Low
  open IsGroupHom
  open S using (∣_∣₂)

  D = π'Gr 14 (S₊∙ 3)

  module On (v : S₊∙ 15 →∙ S₊∙ 12) where
    pre = With.At.by (raise 14 11 2 v) (S₊∙ 3)
    private
      after : π' 6 (S₊∙ 3) → GroupHom Low.B D
      after = S.rec isSetGroupHom λ a → compGroupHom (iterate 11 2 3) (π'∘∙Hom 14 a)

      abstract
        hit : (a : S₊∙ 6 →∙ S₊∙ 3) (z : S₊∙ 12 →∙ S₊∙ 3) → isInKer pre (fst (after ∣ a ∣₂) ∣ z ∣₂)
        hit a z = cong ∣_∣₂ (∘∙-assoc a (raise 11 2 3 z) (raise 14 11 3 v))
          ∙ cong (fst (π'∘∙Hom 17 a)) (sym (Post.natural 14 11 2 z 3 ∣ v ∣₂)
            ∙ cong (fst (iterate 16 4 1)) (TwelfthFiveChart.double ∣ z ∘∙ v ∣₂)
            ∙ pres1 (snd (iterate 16 4 1))) ∙ pres1 (snd (π'∘∙Hom 17 a))

        all : (a : π' 6 (S₊∙ 3)) (z : fst Low.B) → isInKer pre (fst (after a) z)
        all = S.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → S.squash₂ _ _))
          λ a → S.elim (λ _ → S.isSetPathImplicit) (hit a)

    abstract
      vanishes : (x : fst D) → isInKer pre x
      vanishes x = T.rec (S.squash₂ _ _) (λ { (z , p) → cong (fst pre) (sym p) ∙ all d z })
        (TwelfthBottom.all x)

import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspensionComposition using (iterate; module Post)
open import HopfLiftDesuspension using (lift-over-sphere; suspend-composite-at)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import LowProducts using (ν)
open import FourteenEpsilonAxis using (x; y; G; A; pre)
open import FourteenThirdBinary using (cases; value; halves; H)
import LowClassification as Low

open S using (∣_∣₂)
open IsGroupHom

E = suspMapπ'Hom {A = S₊∙ 2} 16
via = compGroupHom (π'∘∙Hom 16 HopfMap) E

private
  R = π'Gr 17 (S₊∙ 3)
  module X = GroupStr (snd R)
  module A = GroupStr (snd A)
  module G = GroupStr (snd G)
  module V = TwelfthThirdProducts.On (ν 7)

  abstract
    factors : (a : S₊∙ 11 →∙ S₊∙ 3) → isInKer via (fst pre ∣ a ∣₂)
    factors a = cong (fst E) (cong ∣_∣₂
      (cong (HopfMap ∘∙_) (cong (a ∘∙_) (suspend-composite-at 12 15 (ν 5) (ν 8))
        ∙ sym (∘∙-assoc a (ν 6) (ν 9))) ∙ sym (∘∙-assoc HopfMap (a ∘∙ ν 6) (ν 9))))
      ∙ Post.natural 16 13 1 (HopfMap ∘∙ (a ∘∙ ν 6)) 1 ∣ ν 9 ∣₂
      ∙ V.vanishes ∣ suspMap 13 (HopfMap ∘∙ (a ∘∙ ν 6)) ∣₂

    marked : isInKer via x
    marked = S.elim {B = λ a → isInKer via (fst pre a)}
      (λ _ → S.isSetPathImplicit) factors Low.generator

    twice : (v : fst G) → Period 2 R (fst via v)
    twice = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong (pos 2 ℤ[ R ]·_) (Post.natural 16 2 1 HopfMap 1 ∣ u ∣₂)
      ∙ send {n = 2} (With.At.by u (S₊∙ 3)) ∣ suspMap 2 HopfMap ∣₂ (Chart.period 1 _ (first 0) _)

    kernel : (v : fst G) → isInKer H v → isInKer via v
    kernel v t = T.rec (X.is-set _ _) (λ { (z , p) → cong (fst via) (sym p)
      ∙ homPresℤ· via z (pos 2) ∙ twice z }) (halves v t)

    other : (v : fst G) → fst H v ≡ y → isInKer via v
    other v t = cong (fst via) (sym (G.·IdR v) ∙ cong (v G.·_) (sym (G.·InvL x)) ∙ G.·Assoc _ _ _)
      ∙ pres· (snd via) _ x ∙ cong₂ X._·_ (kernel _
        (pres· (snd H) v (G.inv x) ∙ cong₂ A._·_ (t ∙ sym value)
          (presinv (snd H) x) ∙ A.·InvR _)) marked ∙ X.·IdR _

abstract
  hopf : (v : fst G) → isInKer via v
  hopf v = T.rec (X.is-set _ _) (Sum.rec (kernel v) (other v)) (cases v)

  zero : (x : π' 17 (S₊∙ 2)) → isInKer E x
  zero = S.elim (λ _ → S.isSetPathImplicit) λ u →
    let (a , t) = lift-over-sphere 14 u in cong (fst E) (sym (cong ∣_∣₂ t)) ∙ hopf ∣ a ∣₂
