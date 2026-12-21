{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthOnto where

-- The previous boundary receives a copy of π₁₈(S⁶) of order 240
-- from a group of order 240. Hence it is injective. This supplies
-- integral desuspension in stem thirteen from S⁷ to S⁶.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective; isSurjective; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import StemSeven.Cyclic120 using (module Chart)
open import SevenFibreHopf using (module Adj; module Source)
open import SevenRestriction using (encode; u; letter; one)
open import MarkedSeventh using (seventh-stem)
open import SuspensionComposition using (iterate)
import JamesCupLift
import SixthFibre
import SixthFibreGap
import TwelfthIntegral
import TwelfthFiveChart
import BoundarySaturation
open IsGroupHom using (pres1)


A = π'Gr 18 (S₊∙ 6)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 18

private
  module Cup = JamesCupLift.At 4
  module Size = Chart 239 (π'Gr 18 (Ω (S₊∙ 13))) (compGroupEquiv (seventh-stem 4)
    (GroupIso→GroupEquiv (invGroupIso (Adj.adj (S₊∙ 12) 18))))

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module G; module F)
  adj = fst (Source.adj 18)
  include = G.A→B 18
  project = F.fib→A 18
  private
    i = G.A→B 17
    δ = F.B→fib 17
    abstract
      mono : isInjective i
      mono x q = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst (G.fib→A 17)) (isContr→isProp (SixthFibreGap.At.fibre h p) v (1π' 18))
        ∙ pres1 (snd (G.fib→A 17)) }) (G.Ker-A→B⊂Im-fib→A 17 x q)

      hits : (x : fst (π'Gr 17 (S₊∙ 6))) → isInIm δ (fst i x)
      hits x = F.Ker-fib→A⊂Im-B→fib 17 (fst i x)
        (isoFunInjective (fst (Source.adj 17)) _ _ (isContr→isProp TwelfthIntegral.seven _ _))

  abstract
    injective : isInjective (F.B→fib 17)
    injective = BoundarySaturation.At.injective Size.bound (fst TwelfthFiveChart.six)
      i (isInjective→isMono i mono) δ hits

    lift-project : isSurjective project
    lift-project y = F.Ker-A→B⊂Im-fib→A 18 y (injective _
      (F.Im-A→B⊂Ker-B→fib 17 _ T.∣ y , refl ∣₁))

    lift-include : isSurjective include
    lift-include y = G.Ker-B→fib⊂Im-A→B 17 y
      (isContr→isProp (SixthFibreGap.At.fibre h p) _ _)

    square : (x : fst A) → fst E₆ x ≡ Iso.fun adj (fst project (fst include x))
    square = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (bot□ {A = S₊∙ 6} 18 f)
      ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

    onto : isSurjective E₆
    onto y = T.rec T.squash₁ (λ { (u , q) → T.map
      (λ { (x , e) → x , square x ∙ cong (Iso.fun adj) (cong (fst project) e ∙ q)
         ∙ Iso.sec adj y }) (lift-include u) }) (lift-project (Iso.inv adj y))

abstract
  onto : isSurjective E₆
  onto x = T.rec T.squash₁ (λ { (h , p) → At.onto h p x }) (Cup.extension encode one u letter)
