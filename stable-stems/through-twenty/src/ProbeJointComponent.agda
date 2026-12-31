{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeJointComponent where

-- The common relative component is chosen before taking any
-- high sections. Availability and equality of the second reading
-- are the only information required from the initial realization.

open import Cubical.Foundations.Prelude

private module MarkedComponentSelection where
  -- If an inhabited system of representatives is constant on
  -- components, its common component comes with a mere witness.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  import MarkedComponent

  module From {Index A : Type} (P : A → Type) (point : Index → A)
    (valid : (i : Index) → P (point i))
    (common : (i j : Index) → T.∥ point i ≡ point j ∥₁)
    (possible : T.∥ Index ∥₁) where
    private
      read : Index → ∥ A ∥₂
      read i = ∣ point i ∣₂
      abstract
        same : (i j : Index) → read i ≡ read j
        same i j = Iso.inv ST.PathIdTrunc₀Iso (common i j)
    component : ∥ A ∥₂
    component = T.rec→Set squash₂ read same possible
    abstract
      computes : (i : Index) → component ≡ ∣ point i ∣₂
      computes i = cong (T.rec→Set squash₂ read same) (T.squash₁ possible T.∣ i ∣₁)
    marked : MarkedComponent.On.Marked P
    marked = component , T.map (λ i → point i , sym (computes i) , valid i) possible

private module ProbeLowerTame where
  -- Apply the three-bit correction and retain the whole relative
  -- component. The low representative supplied by Raw may be arbitrary.

  open import Cubical.Foundations.Pointed
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import SuspendedProjectiveClass using (K)

  private module ProbeTurnAddition where
    -- Appending a rotation changes the relative measurement by addition.
    open import Cubical.Data.Nat using (ℕ; suc)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
    open import PointwiseAdem using (add)
    import ProbeCupDifference
    import EMTrackClass

    module At (k : ℕ) where
      module A = ProbeCupDifference.At-degree k using (module M; reads; right)
      module D = EMTrackClass.At ℤ/2 k using (δ; combine; n)
      open D using (n)
      open A.M using (loop)
      abstract
        append : {x : typ (K (suc n))} (p q : x ≡ pt (K (suc n))) (m : typ (K n)) →
          loop n p (q ∙ sym (cup-loop n m)) ≡ add n (loop n p q) m
        append p q m = A.reads p (q ∙ sym (cup-loop n m)) ∙ D.combine p q (q ∙ sym (cup-loop n m))
          ∙ cong₂ (add n) (sym (A.reads p q)) (A.right q m)

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Sigma using (Σ-syntax)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  open import StableTower using (T₁₂)
  open import ChosenProbe using (reads)
  open import ProbeWideMark using (W; to-U)

  open import TowerProbeEquations using () renaming (module C to G₀)
  import RelativeThirdCoordinate
  import ProbeFifthBase
  import ProbeLowerMeasurements
  import ProbeLowerComponent
  open import ProbeRotationColumns using (M)
  import ProbeRotationAction
  import ProbeLowerRaw
  import ProbeLowerChoice
  import ProbeEarlyPair

  import ProbeFrontCapture
  import ProbeRotationUpstairs
  import ProbeRotationCalibration as Cal
  import ProbeLowerRotation
  import ProbeLowerReadings as Read

  Tagged : (typ W → typ M) → Type
  Tagged u = Σ[ e ∈ u (pt W) ≡ pt M ] Cal.Tame (u , e)
  open import ProbeContext using (U⁺)

  module Over (tower : T₁₂) where
    open ProbeContext.Over tower using (X₃; o₃; Realization)

    open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
    open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
    open ProbeLowerComponent.Over tower using (base)
    open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

    open ProbeLowerRaw.Over tower using (Raw)
    open ProbeLowerRotation.Over tower using (shift; apply)
    open ProbeLowerMeasurements.Over tower using (Comparison; chosen; a₂; a₃; a₄)
    open ProbeLowerChoice.Over tower using (at; Point; corrected)
    open ProbeEarlyPair.Over tower using (Across; Pair; turn; sample; Lifts; Ready)
    open ProbeFrontCapture.Over X₃ o₃ using (move)
    open Read.Over tower using (Total; retreat)
    private
      abstract
        add : (p : Comparison) (a : Input) (r : U⁺ →∙ M) (w : typ W) →
          at p (shift a r) w ≡ ProbeRotationAction.sum (at p a w) (fst r (fst to-U w))
        add p a r w i =
          ProbeTurnAddition.At.append 51 (fst (z)) (a₂ a x) (fst (fst r x)) i ,
          ProbeTurnAddition.At.append 52 (fst (snd (z))) (a₃ a x) (fst (snd (fst r x))) i ,
          ProbeTurnAddition.At.append 53 (snd (snd (z))) (a₄ a x) (snd (snd (fst r x))) i
          where
          x : typ U⁺
          x = fst to-U w
          z : Middle (fst k x)
          z = move (p w) (chosen w)

    module For (p : Comparison) (a : Input) (e : Point p a) (ok : Read.Fits (at p a , e)) where
      u : W →∙ M
      u = at p a , e
      module A = ProbeRotationUpstairs.On u using (adjusted; first; second; direction; along)
      b = shift a A.direction
      private
        abstract
          ready₁ : Ready (base b) p
          ready₁ = subst Tagged (funExt λ w → A.along w ∙ sym (add p a A.direction w))
            (snd A.adjusted , Cal.adjusted u (fst ok) (fst (snd ok)) (snd (snd ok)))

          from : (v : Realization) → Raw v b → Lifts v (corrected p a e)
          from v (g , l , t , h) = g , fst z , input , l , t ,
            cong (λ j → sample (fst j) (snd j)) (snd z)
            where
            z : Σ[ q ∈ Across (first g) ] Path Total (first g , q) (base b , p)
            z = retreat (first g) (base b) h p
            input : Ready (first g) (fst z)
            input = subst (λ j → Ready (fst j) (snd j)) (sym (snd z)) ready₁

      abstract
        realize : (v : Realization) → Raw v a → Lifts v (corrected p a e)
        realize v r = from v (apply v a A.direction A.first A.second r)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)
open import ChosenProbe using (reads)
open import ProbeWideMark using (W)

open import TowerProbeEquations using () renaming (module C to G₀)
import RelativeThirdCoordinate
import ProbeFifthBase
import ProbeLowerMeasurements
import ProbeLowerComponent
import ProbeLowerRaw
import ProbeLowerChoice
import ProbeEarlyPair
import ProbeLowerSquare
import ProbeLowerReadings
import ProbeLowerNormalize

import MarkedComponent

import ProbeContext

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
  open ProbeLowerComponent.Over tower using (base)
  open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

  open ProbeEarlyPair.Over tower using (Pair; Lifts; Reach)
  open ProbeLowerRaw.Over tower using (Raw)
  open ProbeLowerMeasurements.Over tower using (Source; compare; possible)
  open ProbeLowerNormalize.Over tower using (Prepared; normalize)
  open ProbeLowerChoice.Over tower using (at; Point; corrected; agree)
  open ProbeLowerSquare.Over.For tower using (closed)
  open ProbeLowerReadings using (Fits)
  open ProbeLowerTame.Over.For tower using (realize)

  module For (start : Realization → Type) where
    Eligible : Pair → Type
    Eligible a = Σ[ v ∈ Realization ] start v × Lifts v a
    module Mark = MarkedComponent.On Eligible using (Marked)
    Candidates : Realization → Source → Type
    Candidates v p = Σ[ a ∈ Input ] Prepared v (compare p) a ×
      (Σ[ e ∈ Point (compare p) a ] Fits (at (compare p) a , e))
    Trial = Σ[ v ∈ Realization ] start v × (Σ[ p ∈ Source ] Candidates v p)
    select : Trial → Pair
    select (v , t , p , a , r , e , ok) = corrected (compare p) a e

    module Given (reach : Reach) (init : T.∥ Σ[ v ∈ Realization ] start v ∥₁)
      (begin : (v : Realization) → start v → T.∥ Σ[ a ∈ Input ] Raw v a ∥₁)
      (second : (v w : Realization) → start v → start w →
        ∣ fst (w (2 , tt)) ∣₂ ≡ ∣ fst (v (2 , tt)) ∣₂) where
      private
        abstract
          valid : (d : Trial) → Eligible (select d)
          valid (v , t , p , a , r , e , ok) = v , t , realize (compare p) a e ok v (fst r)

          stable : (a b : Trial) → T.∥ select a ≡ select b ∥₁
          stable (v , r , p , a , f , e , h) (w , s , q , b , g , d , k₀) =
            agree p q a b (snd f) (snd g)
              (λ m → closed a b m v w (fst f) (fst g) (second v w r s)) e d

          at-source : (v : Realization) → start v → (p : Source) → T.∥ Candidates v p ∥₁
          at-source v t p = T.rec T.squash₁ step (begin v t)
            where
            finish : (Σ[ a ∈ Input ] Prepared v (compare p) a) → T.∥ Candidates v p ∥₁
            finish (a , f) = T.map (λ z → a , f , z)
              (ProbeLowerReadings.Over.For.obtain tower reach v a (fst f) (compare p))
            step : (Σ[ a ∈ Input ] Raw v a) → T.∥ Candidates v p ∥₁
            step (a , f) = T.rec T.squash₁ finish (normalize reach v (compare p) a f)

          exists : T.∥ Trial ∥₁
          exists = T.rec2 T.squash₁ (λ { (v , t) p →
            T.map (λ z → v , t , p , z) (at-source v t p) }) init possible
      open MarkedComponentSelection.From Eligible select valid stable exists public
        using (marked; component; computes)
