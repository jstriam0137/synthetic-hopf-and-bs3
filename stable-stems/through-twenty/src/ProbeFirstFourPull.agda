{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFirstFourPull where

-- The first four letters vanish simultaneously on the measuring space.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module FourLetterRestriction where
  -- Compatibility of four cohomology equations with precomposition.
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import SuspendedProjectiveClass using (K)
  open IsGroupHom

  module Along {Y B X L G U S : Pointed₀} (p : B →∙ X) (q : Y →∙ B) (cut : Y →∙ L)
    (j : G →∙ X) (k : G →∙ L) (u : U →∙ G) (v : S →∙ G)
    (a : Y →∙ K 46) (b : Y →∙ K 53) (c : Y →∙ K 55) (d : Y →∙ K 60) where

    Result : (S →∙ Y) → Type₀
    Result f = (p ∘∙ (q ∘∙ f) ≡ j ∘∙ v) × (cut ∘∙ f ≡ k ∘∙ v)
      × (∣ a ∘∙ f ∣₂ ≡ 0ₕ∙ 46) × (∣ b ∘∙ f ∣₂ ≡ 0ₕ∙ 53)
      × (∣ c ∘∙ f ∣₂ ≡ 0ₕ∙ 55) × (∣ d ∘∙ f ∣₂ ≡ 0ₕ∙ 60)

    module Via (s : S →∙ U) (t : u ∘∙ s ≡ v) (g : U →∙ Y) where
      abstract
        vanishes : (n : ℕ) (o : Y →∙ K n) → ∣ o ∘∙ g ∣₂ ≡ 0ₕ∙ n → ∣ o ∘∙ (g ∘∙ s) ∣₂ ≡ 0ₕ∙ n
        vanishes n o e = cong ∣_∣₂ (sym (∘∙-assoc o g s))
          ∙ cong (coHomFun∙ n s) e ∙ pres1 (snd (coHomHom∙ n s))

        apply : p ∘∙ (q ∘∙ g) ≡ j ∘∙ u → cut ∘∙ g ≡ k ∘∙ u →
          ∣ a ∘∙ g ∣₂ ≡ 0ₕ∙ 46 → ∣ b ∘∙ g ∣₂ ≡ 0ₕ∙ 53 →
          ∣ c ∘∙ g ∣₂ ≡ 0ₕ∙ 55 → ∣ d ∘∙ g ∣₂ ≡ 0ₕ∙ 60 → Result (g ∘∙ s)
        apply h i v₀ v₁ v₂ v₃ =
          cong (p ∘∙_) (sym (∘∙-assoc q g s)) ∙ sym (∘∙-assoc p (q ∘∙ g) s)
            ∙ cong (_∘∙ s) h ∙ ∘∙-assoc j u s ∙ cong (j ∘∙_) t ,
          sym (∘∙-assoc cut g s) ∙ cong (_∘∙ s) i ∙ ∘∙-assoc k u s ∙ cong (k ∘∙_) t ,
          vanishes 46 a v₀ , vanishes 53 b v₁ , vanishes 55 c v₂ , vanishes 60 d v₃

private module ProbeFirstFour where
  -- The first four letters vanish simultaneously on the enlarged probe.

  private module ProbeThirdVanishing where
    -- The vanishing test applied to the new column on the larger probe.

    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
    open import AdamsTerms using (H; module At)

    private module ThirdLetterBound where
      -- A nonzero first square of m on one normalized reference
      -- kills the entire relation at 61. At 62 it is enough to kill
      -- the second square of m on the space being tested.

      private module ThirdLetterTest where
        -- With the three lower letters zero, rows three and five at the
        -- next stage read precisely the first two squares of letter three.

        private module SingleRowRestriction where
          -- If all coordinates occurring in the tail of a homogeneous
          -- row vanish, its pullback is just the first term.
          open import Cubical.Data.Nat using (ℕ; suc; _+_)
          open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
          open import Cubical.Data.Sigma using (_×_)
          open import Cubical.Data.Unit using (Unit; tt)
          open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
          open import SteenrodChains using (Profile; shift; Word; Key; Chain; _#_)
          open import SteenrodChains using (weight)
          open import FreeSteenrodLayer using (module Layer)
          import SteenrodShift as Shift
          open IsGroupHom

          module Along (P : Profile) (b : ℕ) {Y : Pointed₀} (f : Y →∙ Layer.L P b) where
            module A = At Y
            module M = Layer P b using (module C; expression; fundamental; term)
            d : ℕ → ℕ
            d i = suc b + shift P i

            module AtDegree (u : ℕ) where
              m = suc b + u
              module V = AbGroupStr (snd (H Y m))
              pull = coHomHom∙ {G = ℤ/2} m f

              Silent : Chain → Type₀
              Silent [] = Unit
              Silent ((i # w) ∷ t) = (weight P (i # w) ≡ u) × (output (d i) w ≡ m)
                × (coHomFun∙ (d i) f (M.fundamental i) ≡ 0ₕ∙ (d i)) × Silent t

              private
                abstract
                  drop : (i : ℕ) (w : Word) (p : weight P (i # w) ≡ u) (e : output (d i) w ≡ m) →
                    coHomFun∙ (d i) f (M.fundamental i) ≡ 0ₕ∙ (d i) →
                    fst pull (M.term u (i # w)) ≡ 0ₕ∙ m
                  drop i w p e h = A.R.faithful m _ _
                    (Shift.On.word (Shift.pull f (d i + m)) (d i) w ≤SumLeft (M.fundamental i)
                       m e ≤SumRight (M.term u (i # w)) (M.C.actual u (i # w) p)
                    ∙ cong (A.R.Words.evaluate w)
                       (cong (fst (A.R.embed (d i))) h ∙ pres1 (snd (A.R.embed (d i))))
                    ∙ A.A.unit w ∙ sym (pres1 (snd (A.R.embed m))))

              abstract
                vanish : (t : Chain) → Silent t → fst pull (M.expression u t) ≡ 0ₕ∙ m
                vanish [] _ = pres1 (snd pull)
                vanish ((i # w) ∷ t) (p , e , h , s) = pres· (snd pull) (M.term u (i # w)) (M.expression u t)
                  ∙ cong₂ V._+_ (drop i w p e h) (vanish t s) ∙ V.+IdR _

                single : (x : Key) (t : Chain) → Silent t →
                  fst pull (M.expression u (x ∷ t)) ≡ fst pull (M.term u x)
                single x t s = pres· (snd pull) (M.term u x) (M.expression u t)
                  ∙ cong (fst pull (M.term u x) V.+_) (vanish t s) ∙ V.+IdR _

        open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
        open import Cubical.Data.Bool using (Bool)
        open import Cubical.Data.Unit using (tt)
        open import Cubical.HITs.SetTruncation using (∣_∣₂)
        open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
        open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
        open import SteenrodChains using (_#_; Chain)
        open import StableProfiles using (P2; P3; R3; R5)
        open import AdamsStage using (Spots; module State)
        open import TwentyRelativeStage using (module M)
        import TwentyRelativeLow
        import TwentyRelativeStage as Stage
        open IsGroupHom
        open import TwentyRelativeDomain using (Q)
        open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)

        private
          module A = At M.L
          tail : Chain → Chain
          tail [] = []
          tail (a ∷ s) = s

          abstract
            x : M.term 19 (3 # (1 ∷ [])) ≡ SqRed⁺ 60 1 (M.fundamental 3)
            x = A.R.faithful 61 _ _ (M.C.actual 19 (3 # (1 ∷ [])) refl
              ∙ sym (A.R.word-agrees 60 (1 ∷ []) (M.fundamental 3)))

            y : M.term 20 (3 # (2 ∷ [])) ≡ SqRed⁺ 60 2 (M.fundamental 3)
            y = A.R.faithful 62 _ _ (M.C.actual 20 (3 # (2 ∷ [])) refl
              ∙ sym (A.R.word-agrees 60 (2 ∷ []) (M.fundamental 3)))

        module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
          (ready : State.Ready P3 42 X o 32)
          (presented : State.From.Presented P3 42 X o P2 R3 32)
          (v : Stage.At.Realization l X o ready presented) where
          private
            module O = Stage.At.Given.O l X o ready presented v using (module S)
            module A₁ = TwentyRelativeLow.Over.Given l X o ready presented v using (a₃; a₅)
          open Stage.At.C l X o ready presented using (next)

          module Along (Y : Pointed₀) (g : Y →∙ next)
            (a : ∣ fst (v (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46)
            (b : ∣ fst (v (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
            (c : ∣ fst (v (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55) where
            private
              f : Y →∙ M.L
              f = O.S.q ∘∙ g
              module L = SingleRowRestriction.Along Q 41 f using (module AtDegree)
              module P = L.AtDegree 19 using (single)
              module T = L.AtDegree 20 using (single)
              abstract
                p : coHomFun∙ 46 f (M.fundamental 0) ≡ 0ₕ∙ 46
                p = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 46) refl) ∙ a
                q : coHomFun∙ 53 f (M.fundamental 1) ≡ 0ₕ∙ 53
                q = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl) ∙ b
                r : coHomFun∙ 55 f (M.fundamental 2) ≡ 0ₕ∙ 55
                r = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl) ∙ c

            z : fst (H Y 60)
            z = ∣ fst (v (3 , tt)) ∘∙ g ∣₂

            abstract
              first : coHomFun∙ 61 g A₁.a₃ ≡ SqRed⁺ 60 1 z
              first = Functor.compose ℤ/2 61 g O.S.q (M.expression 19 (R5 3))
                ∙ P.single (3 # (1 ∷ [])) (tail (R5 3))
                  (refl , refl , r , refl , refl , q , refl , refl , p , refl , refl , p ,
                   refl , refl , p , refl , refl , p , tt)
                ∙ cong (coHomFun∙ 61 f) x ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61) refl)

              second : coHomFun∙ 62 g A₁.a₅ ≡ SqRed⁺ 60 2 z
              second = Functor.compose ℤ/2 62 g O.S.q (M.expression 20 (R5 5))
                ∙ T.single (3 # (2 ∷ [])) (tail (R5 5))
                  (refl , refl , r , refl , refl , r , refl , refl , q , refl , refl , p , refl , refl , p , tt)
                ∙ cong (coHomFun∙ 62 f) y ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl)

      open import Cubical.Data.Bool using (Bool)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.HITs.SetTruncation using (∣_∣₂)
      open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
      open import StableProfiles using (P2; P3; R3)
      open import AdamsStage using (Spots; module State)
      open import TwentyRelativeStage using (module M)
      import TwentyRelativeLow
      import TwentyRelativeStage as Stage
      open IsGroupHom
      open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)

      import Cubical.Data.Nat
      open import Cubical.Relation.Nullary using (¬_)
      open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺-natural)
      open import BinarySubspace using (Subspace; kernelOf)
      import TwentyRelativeCoordinates as Coordinate

      module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
        (ready : State.Ready P3 42 X o 32)
        (presented : State.From.Presented P3 42 X o P2 R3 32)
        (v : Stage.At.Realization l X o ready presented) where
        private
          module A₁ = TwentyRelativeLow.Over.Given l X o ready presented v using (a₃; a₅; fifth)
        open Stage.At.C l X o ready presented using (next)

        open Coordinate.Over l X o ready presented using (m)
        module N = ThirdLetterTest.Over l X o ready presented v using (module Along)

        module AtBase (D : Pointed₀) (h : D →∙ next)
          (live : ¬ (SqRed⁺ 60 1 ∣ m ∘∙ h ∣₂ ≡ 0ₕ∙ 61))
          (normal : (i : M.Idx) → ∣ fst (v i) ∘∙ h ∣₂ ≡ 0ₕ∙ (1 Cubical.Data.Nat.+ M.m i)) where
          private
            module R = N.Along D h (normal (0 , tt)) (normal (1 , tt)) (normal (2 , tt)) using (first)
          abstract
            closed : A₁.a₃ ≡ 0ₕ∙ 61
            closed = Coordinate.Over.OverMap.Given.closed l X o ready presented D h v
              (λ p → live (sym (SqRed⁺-natural 60 1 h ∣ m ∣₂) ∙ p))
              (R.first ∙ cong (SqRed⁺ 60 1) (normal (3 , tt)) ∙ pres1 (snd (SqRed⁺Hom {A = D} 60 1)))

          module Restrict (Y : Pointed₀) (g : Y →∙ next)
            (a : ∣ fst (v (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46)
            (b : ∣ fst (v (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
            (c : ∣ fst (v (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55)
            (gap : SqRed⁺ 60 2 ∣ m ∘∙ g ∣₂ ≡ 0ₕ∙ 62) where
            private
              module L = N.Along Y g a b c using (first; second; z)
              f = coHomHom∙ {G = ℤ/2} 62 g
              ker : Subspace (H next 62)
              ker = kernelOf {V = H Y 62} f

            abstract
              first : SqRed⁺ 60 1 L.z ≡ 0ₕ∙ 61
              first = sym L.first ∙ cong (coHomFun∙ 61 g) closed ∙ pres1 (snd (coHomHom∙ 61 g))

              second : SqRed⁺ 60 2 L.z ≡ 0ₕ∙ 62
              second = sym L.second ∙ A₁.fifth ker
                (cong (fst f) (Coordinate.Over.second l X o ready presented)
                  ∙ SqRed⁺-natural 60 2 g ∣ m ∣₂ ∙ gap)

    open import Cubical.Data.Bool using (false)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    open import StableProfiles using (P2; P3; R3)
    open import AdamsStage using (Spots; module State)
    open import TwentyRelativeStage using (module M)
    import TwentyRelativeStage as Stage
    open IsGroupHom
    open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)

    import Cubical.Data.Nat
    import Cubical.Data.Empty
    open import TowerProbe using (G)
    open import TowerProbeEquations using (module C; module I; module From)
    open import ThreeCellNormalized using (D; x)
    open import ThreeCellLines using (module U; first-live)
    import ProbeWideEquations

    import TwentyRelativeCoordinates as Coordinate

    module Over (X : Pointed₀) (o : Spots P3 42 X)
      (ready : State.Ready P3 42 X o 32)
      (presented : State.From.Presented P3 42 X o P2 R3 32)
      (v : Stage.At.Realization false X o ready presented) where
      open Stage.At.C false X o ready presented using (next)
      open Coordinate.Over false X o ready presented using (m)
      module With (h : D →∙ next) (base : ∣ m ∘∙ h ∣₂ ≡ ∣ x ∣₂)
        (normal : (i : M.Idx) → ∣ fst (v i) ∘∙ h ∣₂ ≡ 0ₕ∙ (1 Cubical.Data.Nat.+ M.m i)) where
        private
          live : SqRed⁺ 60 1 ∣ m ∘∙ h ∣₂ ≡ 0ₕ∙ 61 → Cubical.Data.Empty.⊥
          live q = first-live (cong (coHomFun∙ 61 U.A.quotient) (sym (cong (SqRed⁺ 60 1) base) ∙ q)
            ∙ pres1 (snd (coHomHom∙ 61 U.A.quotient)))

        module For (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
          open ProbeWideEquations.On c e using () renaming (U to W)
          module R = ProbeWideEquations.On c e using (M; second)
          module N = ProbeWideEquations.On c e using (trivial)

          module On (g : W →∙ next)
            (a₀ : ∣ fst (v (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46)
            (a₁ : ∣ fst (v (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
            (a₂ : ∣ fst (v (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55)
            (agrees : ∣ m ∘∙ g ∣₂ ≡ R.M) where
            private
              module B = ThirdLetterBound.Over.AtBase.Restrict false X o ready presented
                v D h live normal W g a₀ a₁ a₂ (cong (SqRed⁺ 60 2) agrees ∙ R.second) using (first; second)

            abstract
              bound : ∣ fst (v (3 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 60
              bound = N.trivial ∣ fst (v (3 , tt)) ∘∙ g ∣₂ B.first B.second

  open import Cubical.Data.Nat using (_+_)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import StableTower using (T₁₂)
  open import TwentyRelativeStage using (module M)
  open import TowerProbe using (G)
  open import TowerProbeEquations using (module I; module From) renaming (module C to G₀)
  open import ThreeCellNormalized using (D; x)
  import StableTimeline
  import ProbeWideLow

  import ProbeWideLift

  module Over (t : T₁₂) (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ G₀.h) where
    open StableTimeline.Over t using (o₃; X₃)
    open ProbeWideLow.Over t c e using (module C; U; to-G; Realization; ready; presented; module Given)
    module J = ProbeWideLift.Over t c e using (j; module A; module J; module R)

    m = C.m ∘∙ (C.p ∘∙ C.projection)
    abstract
      bottom : (g : U →∙ C.next) → C.p ∘∙ (C.projection ∘∙ g) ≡ J.j → ∣ m ∘∙ g ∣₂ ≡ J.A.M
      bottom g p = cong ∣_∣₂ (∘∙-assoc C.m (C.p ∘∙ C.projection) g
        ∙ cong (C.m ∘∙_) (∘∙-assoc C.p C.projection g ∙ p)
        ∙ sym (∘∙-assoc C.m J.J.j to-G)) ∙ cong (J.A.pull 60) J.R.read₅

    module At (r : Realization) (h : D →∙ C.next) (base : ∣ m ∘∙ h ∣₂ ≡ ∣ x ∣₂)
      (normal : (i : M.Idx) → ∣ fst (r i) ∘∙ h ∣₂ ≡ 0ₕ∙ (1 + M.m i)) where
      module A = Given r
      Proof = Σ[ z ∈ A.Proof ] ∣ fst (r (3 , tt)) ∘∙ fst z ∣₂ ≡ 0ₕ∙ 60
      abstract
        obtain : T.∥ Proof ∥₁
        obtain = T.map step A.obtain
          where
          step : A.Proof → Proof
          step z@(g , p , _ , a , b , d) = z , ProbeThirdVanishing.Over.With.For.On.bound
            X₃ o₃ ready presented r h base normal c e g a b d (bottom g p)

open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import StableTower using (T₁₂)
open import TwentyRelativeStage using (module M)
open import TowerProbe using (G)
open import TowerProbeEquations using (module I; module From) renaming (module C to G₀)
open import ThreeCellNormalized using (D; x)
import StableTimeline
import ProbeWideLow

import Cubical.Data.Nat
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import TowerProbe using (v; w) renaming (x to x₀)

import ProbePlus
import ProbePlusIntoWide
import MarkedLoopAxis
import ProbeWideEquations
import MarkedLowStage
import ProjectiveAxisOnTower
open IsGroupHom

module Over (t : T₁₂) (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ G₀.h) where
  open StableTimeline.Over t using (o₃; X₃; module B₂)
  open ProbeWideLow.Over t c e using (module C; Realization; ready; presented)
  open ProbePlus.On c e using (U⁺; project)
  private module W = ProbeWideEquations.On c e using (to-G)
  private module L = MarkedLowStage.Over X₃ o₃ using (cut; low)
  module G₁ = ProjectiveAxisOnTower.Over t G x₀ v w
  module K₁ = MarkedLoopAxis.On B₂.S.q L.low G x₀ v w
  module A = ProbeFirstFour.Over t c e

  j = G₁.j ∘∙ project
  k = K₁.k ∘∙ project
  m = C.m ∘∙ (C.p ∘∙ C.projection)
  module Given (r : Realization) where
    Low : (U⁺ →∙ C.next) → Type₀
    Low g = (∣ fst (r (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46) × (∣ fst (r (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
      × (∣ fst (r (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55) × (∣ fst (r (3 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 60)
    Proof = Σ[ g ∈ (U⁺ →∙ C.next) ] (C.p ∘∙ (C.projection ∘∙ g) ≡ j) × (L.cut ∘∙ g ≡ k) × Low g

    module At (h : D →∙ C.next) (base : ∣ m ∘∙ h ∣₂ ≡ ∣ x ∣₂)
      (normal : (i : M.Idx) → ∣ fst (r i) ∘∙ h ∣₂ ≡ 0ₕ∙ (1 + M.m i)) where
      private module P = A.At r h base normal using (obtain)

      private
        module N = FourLetterRestriction.Along C.p C.projection L.cut
          G₁.j K₁.k W.to-G project (fst (r (0 , tt))) (fst (r (1 , tt)))
          (fst (r (2 , tt))) (fst (r (3 , tt))) using (module Via)
      abstract
        obtain : T.∥ Proof ∥₁
        obtain = T.map2 (λ { (s , a) ((g , p , q , a₀ , a₁ , a₂) , a₃) →
          g ∘∙ s , N.Via.apply s a g p q a₀ a₁ a₂ a₃ }) (ProbePlusIntoWide.On.exists c e) P.obtain
