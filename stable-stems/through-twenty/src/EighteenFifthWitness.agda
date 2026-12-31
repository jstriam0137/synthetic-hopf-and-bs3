{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFifthWitness where

-- Normalize the secondary class using the chosen generator of
-- π₉(S³) and the existing ζ coordinate of π₂₁(S¹⁰).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.Cyclic120 using (module Chart)
open import FifthCubicNineLift using (K; H)

private module FifthRimLive where
  -- A primitive degree-ten lift detects a nonzero realization of
  -- v(8ζ). The three-torsion detector descends through the ambiguity
  -- from π₂₄(S¹³), since it kills the entire product correction.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Susp using (north; suspFun)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StemSeven.JamesReading using (module M)
  open import ThreeByThree using (send; Period)
  open import PrimaryHeight using (cancel; powers)
  open import ChosenCharts using (C)
  open import RimProductAxes using (V; E)
  open import RimAxisConstraint using (F; G; p; W)
  open import FifthRimQuotient using (B; Axis; r; i; mark)
  import RimSuspendedCorrection
  open RimSuspendedCorrection.Degree 18 using (E₄)
  import FifthRimQuotient
  import TernaryRimLine
  import CubicJamesDescent
  import RimReadout
  import RimRetraction
  import StemSeven.EtaPre as Pre

  module Read = TernaryRimLine.Degree 18
  module Descent = CubicJamesDescent.Degree 18 using (module By; Cover; E)

  module Given
    (δ : GroupHom K G)
    (exact : (x : fst K) → isInKer δ x → isInIm i x)
    (next : (z : fst G) → isInKer p z → isInIm δ z)
    (forty : (x : fst B) → Period 40 H (fst E₄ x))
    (correct : (v : Axis) (z : fst V) →
      T.∥ Σ[ u ∈ fst K ] (fst δ u ≡ pos 24 ℤ[ G ]· fst (π'∘∙Hom 20 v) z)
        × isInIm E₄ (pos 2 ℤ[ H ]· fst r u) ∥₁)
    (eight : (v : S₊∙ 10 →∙ S₊∙ 4) (z : fst V) → Period 8 W (fst (π'∘∙Hom 20 v) z))
    (e : GroupEquiv (C 504) V)
    (δ₀ : GroupHom (π'Gr 10 M.stage) RimReadout.H)
    (natural : (a : S₊∙ 20 →∙ S₊∙ 9) (x : π' 11 M.stage) →
      fst δ (fst (Pre.With.At.by (suspMap 19 a) M.stage) x)
      ≡ fst (Pre.With.At.by a F) (fst δ₀ x))
    (zero : (x : π' 11 M.stage) → isInKer (M.Q.fib→A 9) (fst δ₀ x))
    (step : isEquiv (fst E)) (onto : isSurjective Read.shift)
    (triple : isSurjective Descent.E) (cover : Descent.Cover 9) where
    module Q = FifthRimQuotient.Given δ exact next forty correct eight e
    private module U = Chart 503 V e using (detect; period)

    abstract
      live : Read.Live (pos 8 ℤ[ V ]· Q.ζ) 168
      live q = snotz (U.detect 168 (cancel {V} 3 8 (inverse 3 8 2 5 refl)
         _ (sym (multiply V Q.ζ 3 168) ∙ U.period _) (powers V Q.ζ 8 168 ∙ q)))

    module At (base : RimRetraction.fold north ≡ north) (w : Axis)
      (test : RimRetraction.fold ∘ suspFun (fst (RimReadout.j ∘∙ w)) ≡ idfun _)
      (v : Axis) (detects : Read.Detects S.∣ v ∣₂) where
      module A = Read.At δ δ₀ natural zero 503 168 refl e step onto base w test v detects
        using (axis; f; products; small; test)
      module D = Descent.By 0 refl triple 56 9 (inverse 3 56 2 37 refl)
        cover U.period A.f A.small A.products using (descend)

      abstract
        nonzero : (y : fst K) → fst δ y ≡ Q.By.target v → ¬ (mark y ≡ 1π' 23)
        nonzero y t k = A.axis _ live (cong (fst A.test) (sym t)
          ∙ cancel {Read.Read.D} 3 80 (inverse 3 80 2 53 refl) _ (A.small y)
            (sym (homPresℤ· A.f y (pos 80))
              ∙ D.descend _ (homPresℤ· r y (pos 80) ∙ k)))

private module FifthRimSelection where
  -- Both lifts defining the secondary class may be made under
  -- truncation. Changing the first lift adds a suspended product,
  -- and changing the second adds a bottom class. Scaling by 80
  -- removes the two ambiguities simultaneously.
  open import Cubical.Foundations.HLevels using (isPropΠ; isSetΠ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Susp using (north; suspFun)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StemSeven.JamesReading using (module M)
  open import ThreeByThree using (send; Period)
  open import PrimaryHeight using (cancel; powers)
  open import ChosenCharts using (C)
  open import RimProductAxes using (V; E)
  open import RimAxisConstraint using (F; G; p; W)
  open import FifthRimQuotient using (B; Axis; r; i; mark)
  import RimSuspendedCorrection
  open RimSuspendedCorrection.Degree 18 using (E₄)
  import FifthRimQuotient
  import TernaryRimLine
  import CubicJamesDescent
  import RimReadout
  import RimRetraction
  import StemSeven.EtaPre as Pre

  module Read = TernaryRimLine.Degree 18
  module Descent = CubicJamesDescent.Degree 18

  open IsGroupHom
  open S using (∣_∣₂)
  P = π'Gr 9 (S₊∙ 4)
  p₀ = M.Q.fib→A 9
  D = π'Gr 10 M.stage

  module Given
    (δ : GroupHom K G)
    (exact : (x : fst K) → isInKer δ x → isInIm i x)
    (next : (z : fst G) → isInKer p z → isInIm δ z)
    (forty : (x : fst B) → Period 40 H (fst E₄ x))
    (correct : (v : Axis) (z : fst V) →
      T.∥ Σ[ u ∈ fst K ] (fst δ u ≡ pos 24 ℤ[ G ]· fst (π'∘∙Hom 20 v) z)
        × isInIm E₄ (pos 2 ℤ[ H ]· fst r u) ∥₁)
    (eight : (v : S₊∙ 10 →∙ S₊∙ 4) (z : fst V) → Period 8 W (fst (π'∘∙Hom 20 v) z))
    (e : GroupEquiv (C 504) V)
    (δ₀ : GroupHom (π'Gr 10 M.stage) RimReadout.H)
    (natural : (a : S₊∙ 20 →∙ S₊∙ 9) (x : π' 11 M.stage) →
      fst δ (fst (Pre.With.At.by (suspMap 19 a) M.stage) x)
      ≡ fst (Pre.With.At.by a F) (fst δ₀ x))
    (liftable : (u : fst RimReadout.H) → isInKer p₀ u → isInIm δ₀ u)
    (products : (a : S₊∙ 20 →∙ S₊∙ 9) (x : fst D) →
       isInIm E₄ (pos 2 ℤ[ H ]· fst r (fst (Pre.With.At.by (suspMap 19 a) M.stage) x)))
    (onto : isSurjective Read.shift) where
    module Q = FifthRimQuotient.Given δ exact next forty correct eight e
    private
      module A = GroupStr (snd RimReadout.H)
      module B = GroupStr (snd G)
      module C = GroupStr (snd K)
      module X = GroupStr (snd H)
      module Y = GroupStr (snd P)
      z = pos 8 ℤ[ V ]· Q.ζ

      module At (v w : Axis) (p : fst p₀ ∣ v ∣₂ ≡ fst p₀ ∣ w ∣₂)
        (x y : fst K) (l : fst δ x ≡ Q.By.target v) (r' : fst δ y ≡ Q.By.target w) where
        u = ∣ v ∣₂ A.· A.inv ∣ w ∣₂
        difference = x C.· C.inv y
        abstract
          same : (a : S₊∙ 20 →∙ S₊∙ 9) → ∣ suspMap 19 a ∣₂ ≡ z →
            (t : fst D) → fst δ₀ t ≡ u → mark x ≡ mark y
          same a q t h = GroupTheory.·CancelR H (X.inv (mark y))
            (cong (mark x X.·_) (sym (presinv (snd Q.Image.scale) y))
            ∙ sym (pres· (snd Q.Image.scale) x _) ∙ Q.Image.compare difference _
              (pres· (snd δ) _ _ ∙ cong₂ B._·_ (l ∙ cong (fst (π'∘∙Hom 20 v)) (sym q))
                (presinv (snd δ) y ∙ cong B.inv (r' ∙ cong (fst (π'∘∙Hom 20 w)) (sym q)))
                ∙ cong (fst b ∣ v ∣₂ B.·_) (sym (presinv (snd b) ∣ w ∣₂))
                ∙ sym (pres· (snd b) _ _) ∙ cong (fst b) (sym h) ∙ sym (natural a t))
            ∙ Q.adjust _ (products a t) ∙ sym (X.·InvR _))
            where
            b : GroupHom RimReadout.H G
            b = Pre.With.At.by a F

          unique : mark x ≡ mark y
          unique = T.rec (X.is-set _ _) (λ { (v , q) → all v q }) (onto z)
            where
            all : (b : π' 20 (S₊∙ 9)) → fst Read.shift b ≡ z → mark x ≡ mark y
            all = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → X.is-set _ _)) λ a q →
              T.rec (X.is-set _ _) (λ { (t , h) → same a q t h })
                (liftable u (pres· (snd p₀) ∣ v ∣₂ (A.inv ∣ w ∣₂) ∙ cong₂ Y._·_ p (presinv (snd p₀) ∣ w ∣₂) ∙ Y.·InvR _))

    module Select (u : fst P) (hit : isInIm p₀ u) where
      Witness : fst H → Type₀
      Witness t = Σ[ v ∈ Axis ] Σ[ y ∈ fst K ] (fst p₀ ∣ v ∣₂ ≡ u)
        × (fst δ y ≡ Q.By.target v) × (mark y ≡ t)

      Choice = Σ[ t ∈ fst H ] T.∥ Witness t ∥₁
      private
        abstract
          unique : isProp Choice
          unique (x , a) (y , b) = Σ≡Prop (λ _ → T.squash₁) (T.rec2 (X.is-set _ _)
            (λ { (v , s , p , q , l) (w , t , r , e , h) →
              sym l ∙ At.unique v w (p ∙ sym r) s t q e ∙ h }) a b)

          choice : Choice
          choice = T.rec unique (λ { (v , p) → all v p }) hit
            where
            all : (v : fst RimReadout.H) → fst p₀ v ≡ u → Choice
            all = S.elim (λ _ → isSetΠ λ _ → isProp→isSet unique) λ v p →
              T.rec unique (λ { (y , q) → mark y , T.∣ v , y , p , q , refl ∣₁ }) (Q.By.choose v)

      value = fst choice
      represents = snd choice

      abstract
        period : Period 3 H value
        period = T.rec (X.is-set _ _) (λ { (v , y , _ , q , l) →
          subst (Period 3 H) l (Q.By.At.period v y q) }) represents

import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import UnstableClient using (nine-three)
open import ChosenCharts using (module All)
open import EighteenRimEntrance using (eight; triple; shift; step)
open import EighteenFourthCubic using (forty)
open import RimShift using (module Lo; module Bound; module Correction)
open import RimProductAxes using (V)
open import FifthRimQuotient using (Axis; mark)
import RimPrimitive as P
import RimProjection
import RimDesuspension
import RimRetraction
import FifthRimNonzero

import FifthCubicBridge
open S using (∣_∣₂)

module Hi = Bound.At 20
module Axes = All RimProjection.complete
module Low = Chart 2 P.V nine-three
module Lifted = Correction 18
module Mark = FifthRimSelection.Given Hi.δ Hi.exact Hi.exact-next forty
  (Lifted.correct shift) eight Axes.twenty-one-ten Lo.δ Bound.natural
  Lo.exact-next Lifted.At.image shift
origin = Low.generator
module Selected = Mark.Select (fst P.E origin) (FifthRimNonzero.suspended origin)
open Selected public using (value; period; represents; Witness)
ζ = Chart.generator 503 V Axes.twenty-one-ten

private
  module A = GroupStr (snd P.V)
  module Live = FifthRimLive.Given Hi.δ Hi.exact Hi.exact-next forty
    (Lifted.correct shift) eight Axes.twenty-one-ten Lo.δ Bound.natural Lo.zero
    step shift triple FifthCubicBridge.On.By.divide-nine using (module At)

  abstract
    initial : ¬ (origin ≡ 1π' 9)
    initial k = snotz (Low.detect 1 (A.·IdR _ ∙ k))

  module By (v : Axis) (p : fst P.p ∣ v ∣₂ ≡ fst P.E origin) where
    private
      detects : FifthRimLive.Read.Detects ∣ v ∣₂
      detects g h a b s = P.At.For.detects b origin initial (s ∙ p) g h a

    abstract
      nonzero : (y : fst K) → fst Hi.δ y ≡ fst (π'∘∙Hom 20 v) (pos 8 ℤ[ V ]· ζ) →
        ¬ (mark y ≡ 1π' 23)
      nonzero y t k = T.rec2 Empty.isProp⊥ (λ { base (w , q) → Live.At.nonzero base w
        (RimRetraction.marked (RimDesuspension.Pair.j ∘∙ w) q) v detects y t k })
        RimRetraction.choose RimDesuspension.marked

abstract
  nonzero : ¬ (value ≡ 1π' 23)
  nonzero k = T.rec Empty.isProp⊥ (λ { (v , y , p , t , m) → By.nonzero v p y t (m ∙ k) }) represents
