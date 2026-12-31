{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeEarlyCompletion where

-- Any input over the restricted pair can be put in final form.
-- First select the ninth track. Then normalize the integral
-- coordinate, the fourth bit and the last row, preserving that track.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)

private module ProbeNinthReplacement where
  -- Replace a single track of a pointed map, allowing its new
  -- pointing to be chosen under propositional truncation.
  open import Cubical.Data.Fin using (Fin)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import TwentyRelativeDomain using (P)

  open import ProbeUpperAlignment using (L)
  import ProbeUpperAlignment

  open import Cubical.Homotopy.Connected using (isConnectedPathP)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)

  module On {U B : Pointed₀} (q : B →∙ L) (g : U →∙ fiber∙ q) where
    open ProbeUpperAlignment.On q using (Y; part; slice)
    Slot = (x : typ U) → slice (9 , tt) (fst (fst g x))
    module Set-at (v : Slot) where
      each : (x : typ U) (i : Fin 10) → slice i (fst (fst g x))
      each x = λ where
        (0 , tt) → part (fst g x) (0 , tt)
        (1 , tt) → part (fst g x) (1 , tt)
        (2 , tt) → part (fst g x) (2 , tt)
        (3 , tt) → part (fst g x) (3 , tt)
        (4 , tt) → part (fst g x) (4 , tt)
        (5 , tt) → part (fst g x) (5 , tt)
        (6 , tt) → part (fst g x) (6 , tt)
        (7 , tt) → part (fst g x) (7 , tt)
        (8 , tt) → part (fst g x) (8 , tt)
        (9 , tt) → v x
      s : typ U → typ Y
      s x = fst (fst g x) , λ j i → each x i j
      Root = s (pt U) ≡ pt Y
      make : Root → U →∙ Y
      make a = s , a
      private
        p = cong fst (snd g)
        Point = PathP (λ i → slice (9 , tt) (p i)) (v (pt U)) (part (pt Y) (9 , tt))
        put : Point → Root
        put h r = p r , λ j i → steps i r j
          where
          steps : (i : Fin 10) → PathP (λ t → slice i (p t)) (each (pt U) i) (part (pt Y) i)
          steps = λ where
            (0 , tt) → λ t j → snd (snd g t) j (0 , tt)
            (1 , tt) → λ t j → snd (snd g t) j (1 , tt)
            (2 , tt) → λ t j → snd (snd g t) j (2 , tt)
            (3 , tt) → λ t j → snd (snd g t) j (3 , tt)
            (4 , tt) → λ t j → snd (snd g t) j (4 , tt)
            (5 , tt) → λ t j → snd (snd g t) j (5 , tt)
            (6 , tt) → λ t j → snd (snd g t) j (6 , tt)
            (7 , tt) → λ t j → snd (snd g t) j (7 , tt)
            (8 , tt) → λ t j → snd (snd g t) j (8 , tt)
            (9 , tt) → h
      abstract
        exists : T.∥ Root ∥₁
        exists = T.map put (inhabited (isConnectedPathP 1 {A = λ i → slice (9 , tt) (p i)}
          (isConnectedPath 2 (isConnectedSubtr 3 62 (isConnectedEM 64)) _ _) (v (pt U)) (part (pt Y) (9 , tt))))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂)
open import ChosenProbe using (c; reads)

open import ProbeTopMismatch using (connected) renaming (A to Tail)
import ProbeStrictNormal

import ProbeEarlyPair
import ProbeUpperVariation
import ProbePlusComparison

import RelativeThirdCoordinate
import ProbeWideEquations
import PointwiseProbeNull

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open ProbeEarlyPair.Over tower using (Pair; Across; first; last; aligned; Low; Pin; Ready; Lifts;
    Reach; sample; view; module At-test; module Side)
  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  private
    cu = ProbePlusComparison.On.base (c , reads)
    module V = ProbeUpperVariation.Over X₃ o₃ ready presented using (module Over-map)
    module A₀ = ProbeStrictNormal.Over tower using (module At-map)
  module With (reach : Reach) (v : Realization) (a : Pair) where
    open At-test reach using (strip; Details; module At-view)
    open At-test.At-row reach v using (Final)

    module Correct (g : U⁺ →∙ Y) (d : Details a (view g)) (l : Low g v) (t : Pin g) where
      module J = A₀.At-map g v l t using (Good; obtain)
      abstract
        result : T.∥ Final a ∥₁
        result = T.map (λ { (h , e , b , u , f , w) →
          h , subst (Details a) (sym e) d , u , f , w , T.∣ g , l , t , cong strip e , b ∣₁ }) J.obtain

    module Prepare (g : U⁺ →∙ Y) (p : Across (first g)) (r : Ready (first g) p)
        (l : Low g v) (t : Pin g) (e : sample (first g) p ≡ a) where
      module J = At-view.L (view g) p using (path; normalize; Marked; Track)
      private
        abstract
          track : T.∥ J.Track ∥₁
          track = T.map (λ h x i → fst (h i) x) (Iso.fun ST.PathIdTrunc₀Iso
            (fst l ∙ cong (coHomFun∙ 60 Reading.project) (sym ProbeWideEquations.aux-class)
              ∙ cong ∣_∣₂ (→∙Homogeneous≡ {f∙ = ProbeWideEquations.aux ∘∙ Reading.project}
                  {g∙ = PointwiseProbeNull.input} (isHomogeneousEM {G = ℤ/2} 60) refl)))

        module Chosen (k : J.Marked) where
          module R₀ = ProbeNinthReplacement.On.Set-at C.F.q g (J.path k)
            using (Root; make; exists)
          module Given (s : R₀.Root) where
            h = R₀.make s
            module B = V.Over-map.Along v cu g h (aligned g h refl refl) using (same)
            abstract
              initial : Low h v
              initial = (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ fst l) ,
                (fst B.same ∙ fst (snd l)) , (fst (snd B.same) ∙ fst (snd (snd l))) ,
                (fst (snd (snd B.same)) ∙ fst (snd (snd (snd l)))) ,
                (snd (snd (snd B.same)) ∙ snd (snd (snd (snd l))))
              start : Details a (view h)
              start = p , r , (k , (λ _ → refl)) , e
              finish : T.∥ Final a ∥₁
              finish = Correct.result h start initial t

          abstract
            possible : T.∥ Final a ∥₁
            possible = T.rec T.squash₁ Given.finish R₀.exists

      abstract
        done : T.∥ Final a ∥₁
        done = T.rec T.squash₁ (λ u → Chosen.possible (J.normalize u)) track

    abstract
      obtain : Lifts v a → T.∥ Final a ∥₁
      obtain (g , p , r , l , t , e) = Prepare.done g p r l t e
