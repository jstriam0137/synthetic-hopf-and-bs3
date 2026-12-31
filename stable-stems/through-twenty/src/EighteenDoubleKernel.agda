{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenDoubleKernel where

-- A half of W₁₇η² in the double-suspension kernel. Subtract a
-- product with η to make the half vanish after two suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum as Sum using ()
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import WhiteheadReadout using (module TwoCases)
open import SuspensionComposition using (iterate; raise)
open import LowProducts using (η)
open import EighteenUpperColumns using (A₁₇; A₁₈; module Eighteen; E₁₇; E₁₈)
open import EighteenMooreBoundary using (half; module Q₁₇)
open import EighteenMoorePinch using (last; read)
open import EighteenOrders using (seventeen-mono; eighteen-mono)
import SeventeenCritical
import BinaryWhiteheadColumn
import RightSuspension
import IndexedSuspensions as I
import StemSeven.EtaPre as Pre
import CorrectedMultiple
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import ChosenCharts using (C)
open import Cubical.Data.Fin.Base using (fone)
import CompositeKernel
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

module Q₁₈ = BinaryWhiteheadColumn.Column (first 32) Eighteen.Current.attaching E₁₈
  Eighteen.Current.killed (Eighteen.Current.preimage (16 , refl) (15 , refl))

private
  module S = TwoCases (second-stem 29)
  module P = TwoCases (first 32)
  module Order = Chart 1 (π'Gr 34 (S₊∙ 34)) (first 31)
  c = π'-comm 33 {A = S₊∙ 17}
  early = iterate 33 16 2

  module Removal (g : S₊∙ 34 →∙ S₊∙ 33) where
    module R = RightSuspension.Along 32 33 16 g
    abstract
      two : (x : fst (π'Gr 33 (S₊∙ 17))) → Period 2 A₁₇ (fst R.by x)
      two = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        send {n = 2} (π'∘∙Hom 34 u) ST.∣ suspMap 33 g ∣₂ (Order.period _)

    module Fix = CorrectedMultiple.Along c early last R.by (R.after 2)
      (R.natural 2) SeventeenCritical.double 2 two
    open Fix public using (correct)

  module Fix = Removal (raise 12 11 21 (η 9))

  abstract
    transition : (v : fst A₁₇) → isInIm read (fst last v) → isInIm (Fix.R.after 2) (fst last v)
    transition v = subst (λ (q : S₊∙ 36 →∙ S₊∙ 35) → isInIm (Pre.With.At.by q (S₊∙ 19)) (fst last v))
      (I.Maps.unpack 35 34 (raise 12 11 23 (η 9)) (raise 33 32 2 (raise 12 11 21 (η 9)))
        (I.combine 12 11 21 2 (η 9)))

abstract
  live : ¬ (Q₁₇.w ≡ 1π' 35)
  live p = S.live (seventeen-mono S.one p)

  next-live : ¬ (Q₁₈.w ≡ 1π' 36)
  next-live p = P.live (eighteen-mono P.one p)

  projects : (x : fst A₁₇) → pos 2 ℤ[ A₁₇ ]· x ≡ Q₁₇.w → isInKer last x →
    fst E₁₇ x ≡ Q₁₈.w
  projects x t p = T.rec (ST.squash₂ _ _) (Sum.rec
    (λ z → Empty.rec (live (sym t ∙ Q₁₇.two x z))) (λ z → z)) (Q₁₈.possible (fst E₁₇ x) p)

  lift-half : T.∥ Σ[ x ∈ fst A₁₇ ] (pos 2 ℤ[ A₁₇ ]· x ≡ Q₁₇.w) × (fst E₁₇ x ≡ Q₁₈.w) ∥₁
  lift-half = T.rec T.squash₁ (λ { (v , t , p) → T.map
    (λ { (x , q , e) → x , q ∙ t , projects x (q ∙ t) e }) (Fix.correct v (transition v p)) }) half

-- The four lifts form a cyclic group, with W₁₇η² as its midpoint.
private
  module A = CompositeKernel.Line E₁₇ Q₁₇.w Q₁₇.killed Q₁₇.possible
  module B = CompositeKernel.Line E₁₈ Q₁₈.w Q₁₈.killed Q₁₈.possible
  module D = CompositeKernel.Four E₁₇ E₁₈ A.bound B.bound Q₁₇.w Q₁₇.period live

module Chosen (x : fst A₁₇) (t : pos 2 ℤ[ A₁₇ ]· x ≡ Q₁₇.w) (p : fst E₁₇ x ≡ Q₁₈.w) where
  private module W = D.With x (cong (fst E₁₈) p ∙ Q₁₈.killed) t
  chart : GroupEquiv (C 4) (kerGroup (compGroupHom E₁₇ E₁₈))
  chart = W.chart

  abstract
    at-one : fst (fst (fst chart) fone) ≡ x
    at-one = W.first

abstract
  kernel : T.∥ GroupEquiv (C 4) (kerGroup (compGroupHom E₁₇ E₁₈)) ∥₁
  kernel = T.map (λ { (x , t , p) → Chosen.chart x t p }) lift-half
