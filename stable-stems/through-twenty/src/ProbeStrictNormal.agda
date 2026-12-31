{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeStrictNormal where

-- Normalize the last two readings while preserving the first five
-- tracks and the ninth track pointwise.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import SuspendedProjectiveClass using (K)

private module ProbeStrictIntegral where
  -- Characterize a correction which leaves the lower slots and
  -- the square-four comparison fixed pointwise.
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_<_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import AdamsTerms using (H; module At)
  open IsGroupHom

  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Data.Nat.Order using (≤-trans)
  import Cubical.Data.Nat
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  import Cubical.HITs.Truncation as Tr
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import StableProfiles using (P3; P2; R3)
  open import AdamsStage using (Spots; module State)
  open import TwentyRelativeDomain using (module I)
  import ProbeCoefficientAxis as Axis
  import ProbeStrictTranslation as Translate
  import ProbeIntegralShift as Old
  import TwentyRelativeStage as Stage
  import StableFiberCohomology as Exact

  private
    abstract
      gap : (d : ℕ) → d < 63 → (x : fst (H I.Z d)) → x ≡ 0ₕ∙ d
      gap d (m , p) = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ y →
          cong (Tr.rec (hLevelEM ℤ/2 d) (fst u))
             (isContr→isProp h Tr.∣ y ∣ₕ Tr.∣ pt I.Z ∣ₕ) ∙ snd u))
        where
        h : isConnected (2 + d) (typ I.Z)
        h = isConnectedSubtr (2 + d) m
          (subst (λ z → isConnected z (typ I.Z)) (sym (Cubical.Data.Nat.+-suc m (suc d)))
            (subst (λ z → isConnected (suc z) (typ I.Z)) (sym p) (isConnectedKn 62)))

  module Over (X : Pointed₀) (o : Spots P3 42 X)
      (ready : State.Ready P3 42 X o 32)
      (presented : State.From.Presented P3 42 X o P2 R3 32) where
    module A = Axis.Over X o using (module C; α; φ; b; integral; q)

    module S = Stage.At false X o ready presented using (Realization; module W)
    module Shift = Translate.On.With X o S.W.E.connected using (Choice; exists; module Given)
    open Shift public using (Choice; exists)
    Y = A.C.next
    module With (r : Choice) where
      module D = Shift.Given r using (translate; effect)
      open D public using (translate)
      abstract
        preserves : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) (d : ℕ) →
          d < 63 → (u : fst (H Y d)) → coHomFun∙ d (translate f g) u ≡ coHomFun∙ d f u
        preserves {U} f g d p u = D.effect f g d (≤-trans (Cubical.Data.Nat.Order.suc-≤-suc p) (41 , refl)) u
          ∙ cong (coHomFun∙ d f u V₀.+_) (cong (coHomFun∙ d g) (gap d p (coHomFun∙ d A.integral u))
            ∙ pres1 (snd (coHomHom∙ d g))) ∙ V₀.+IdR _
          where module V₀ = AbGroupStr (snd (H U d))
      module For (v : S.Realization) where
        u = ∣ fst (v (5 , tt)) ∣₂
        abstract
          last : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) →
            coHomFun∙ 63 (translate f g) u ≡ AbGroupStr._+_ (snd (H U 63))
              (coHomFun∙ 63 f u) ∣ I.s ∘∙ g ∣₂
          last {U} f g = D.effect f g 63 (40 , refl) u
            ∙ cong (AbGroupStr._+_ (snd (H U 63)) (coHomFun∙ 63 f u))
              (cong (coHomFun∙ 63 g) (Old.Over.For.integral X o ready presented v))

private module ProbeStrictUpper where
  -- Change the tracks numbered 5 and 6 independently while leaving
  -- the other tracks literally untouched. These two changes read as
  -- the first squares of the parameters in rows 5 and 4 respectively.
  open import Cubical.Data.Bool using (false)
  import Cubical.Data.Nat
  import Cubical.Data.Nat.Order
  open import Cubical.Homotopy.Connected
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import AdamsTerms using (H; module At)
  open ST using (∣_∣₂)
  open IsGroupHom

  open import StableProfiles using (P2; P3; R3)
  open import AdamsStage using (Spots; module State)
  import ProbeUpperRestriction as Restrict
  import TwentyRelativeStage as Stage
  import ProbeUpperAlignment
  import ProbeUpperTurns
  open import Cubical.Data.Fin using (Fin)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel)
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop-zero)
  import LoopTrackSum

  module Over (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32)
    (v : Stage.At.Realization false X o ready presented) where
    module A = Restrict.Over X o ready presented v
      using (module C; module V; module Full; a₀; a₁; a₂; a₃; a₄; a₅)

    open ProbeUpperAlignment.On A.C.F.q using (part; slice)
    Y = A.C.next
    module At-map {U : Pointed₀} (cu : isConnected 42 (typ U)) (g : U →∙ Y)
        (a : U →∙ K 62) (b : U →∙ K 60) where
      module P = A.Full U a b (const∙ _ _) (const∙ _ _) (const∙ _ _)
        using (j; module A; fourth; fifth)
      module V = ProbeUpperTurns.From U a b (const∙ _ _) (const∙ _ _) using (loop; reads)
      module J = LoopTrackSum.Along A.C.F.q U 40 cu P.A.v g using (shift; formula)
      each : (x : typ U) (i : Fin 10) → slice i (fst (fst g x))
      each x = λ where
        (0 , tt) → part (fst g x) (0 , tt)
        (1 , tt) → part (fst g x) (1 , tt)
        (2 , tt) → part (fst g x) (2 , tt)
        (3 , tt) → part (fst g x) (3 , tt)
        (4 , tt) → part (fst g x) (4 , tt)
        (5 , tt) → part (fst J.shift x) (5 , tt)
        (6 , tt) → part (fst J.shift x) (6 , tt)
        (7 , tt) → part (fst g x) (7 , tt)
        (8 , tt) → part (fst g x) (8 , tt)
        (9 , tt) → part (fst g x) (9 , tt)
      private
        abstract
          idle : {B : Type} {x y z : B} (p : x ≡ z) (q : y ≡ z) (l : z ≡ z) → l ≡ refl →
            p ≡ p ∙ (sym q ∙ sym (l ∙ sym q))
          idle p q l e = rUnit p ∙ cong (p ∙_) (sym (lCancel q)
            ∙ cong (sym q ∙_) (cong sym (lUnit (sym q) ∙ cong (_∙ sym q) (sym e))))

        one : (x : typ U) (i : Fin 10) → each x i ≡ part (fst J.shift x) i
        one x = λ where
          (0 , tt) → idle (part (fst g x) (0 , tt)) (part (pt Y) (0 , tt)) (λ k → V.loop x k (0 , tt)) (V.reads x (0 , tt) ∙ cup-loop-zero 45)
          (1 , tt) → idle (part (fst g x) (1 , tt)) (part (pt Y) (1 , tt)) (λ k → V.loop x k (1 , tt)) (V.reads x (1 , tt) ∙ cup-loop-zero 48)
          (2 , tt) → idle (part (fst g x) (2 , tt)) (part (pt Y) (2 , tt)) (λ k → V.loop x k (2 , tt)) (V.reads x (2 , tt) ∙ cup-loop-zero 52)
          (3 , tt) → idle (part (fst g x) (3 , tt)) (part (pt Y) (3 , tt)) (λ k → V.loop x k (3 , tt)) (V.reads x (3 , tt) ∙ cup-loop-zero 53)
          (4 , tt) → idle (part (fst g x) (4 , tt)) (part (pt Y) (4 , tt)) (λ k → V.loop x k (4 , tt)) (V.reads x (4 , tt) ∙ cup-loop-zero 54)
          (5 , tt) → refl
          (6 , tt) → refl
          (7 , tt) → idle (part (fst g x) (7 , tt)) (part (pt Y) (7 , tt)) (λ k → V.loop x k (7 , tt)) (V.reads x (7 , tt) ∙ cup-loop-zero 62)
          (8 , tt) → idle (part (fst g x) (8 , tt)) (part (pt Y) (8 , tt)) (λ k → V.loop x k (8 , tt)) (V.reads x (8 , tt) ∙ cup-loop-zero 63)
          (9 , tt) → idle (part (fst g x) (9 , tt)) (part (pt Y) (9 , tt)) (λ k → V.loop x k (9 , tt)) (V.reads x (9 , tt) ∙ cup-loop-zero 63)
        out : typ U → typ Y
        out x = fst (fst g x) , λ j i → each x i j
        reach : (x : typ U) → out x ≡ fst J.shift x
        reach x r = fst (fst g x) , λ j i → one x i r j

      shift : U →∙ Y
      shift = out , reach (pt U) ∙ snd J.shift
      abstract
        fourth : coHomFun∙ 61 shift A.a₄ ≡
          AbGroupStr._+_ (snd (H U 61)) (coHomFun∙ 61 g A.a₄) (SqRed⁺ 60 1 ∣ b ∣₂)
        fourth = Functor.homotopy ℤ/2 61 shift J.shift reach A.a₄
          ∙ J.formula 61 (19 , refl) A.a₄
          ∙ cong (AbGroupStr._+_ (snd (H U 61)) (coHomFun∙ 61 g A.a₄)) P.fourth

        fifth : coHomFun∙ 63 shift A.a₅ ≡
          AbGroupStr._+_ (snd (H U 63)) (coHomFun∙ 63 g A.a₅) (SqRed⁺ 62 1 ∣ a ∣₂)
        fifth = Functor.homotopy ℤ/2 63 shift J.shift reach A.a₅
          ∙ J.formula 63 (17 , refl) A.a₅
          ∙ cong (AbGroupStr._+_ (snd (H U 63)) (coHomFun∙ 63 g A.a₅)) P.fifth

open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂)
open import AdamsTerms using (H)
import TwentyRelativeStage as Stage
import TwentyRelativeDomain
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (W)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import TowerProbeEquations using (module C)
import ProbeEarlyData
import ProbePlusComparison
import ProbeUpperVariation
import ProbePlusPinned
import ProbeStrictTranslation
import ProbeSixthRow
open import TwentyRelativeDomain using () renaming (module I to Top)
import RelativeThirdCoordinate
open IsGroupHom

import ProbeFifthBase

import ProbeUpperAlignment
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (module At)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin; tag; module For)
  open ProbePlusPinned.On c reads using (s)
  private module I₀ = ProbeStrictIntegral.Over X₃ o₃ ready presented using (Choice; exists; module With)
  module D = ProbeUpperVariation.Over X₃ o₃ ready presented using (module Over-map)
  open ProbeUpperAlignment.On (TwentyRelativeDomain.On.F.q false X₃ o₃) using (part)
  private
    module J = AbGroupStr (snd (H U⁺ 63))
    module B = AbGroupStr (snd Scalars)
    cu = ProbePlusComparison.On.base (c , reads)
    sq : fst (H U⁺ 60) → fst (H U⁺ 63)
    sq b = SqRed⁺ 61 2 (SqRed⁺ 60 1 b)
    abstract
      repeat : (i : Bool) → (i B.+ i) ≡ false
      repeat false = refl
      repeat true = refl

  open ProbeEarlyData.Over X₃ o₃ using (Early)
  module C₀ = TwentyRelativeDomain.On false X₃ o₃ using (m)
  View = Σ[ a ∈ Early ] Sq⁺ 60 4 (fst C₀.m (fst (fst a))) ≡ pt (K 64)
  view : (U⁺ →∙ Y) → typ U⁺ → View
  view h x = first h x , part (fst h x) (9 , tt)
  module At-map (g : U⁺ →∙ Y) (v : Realization) (p : Low g v) (pin : Pin g) where
    module A = For g v p using (x; change; residual)
    fourth = ∣ fst (v (4 , tt)) ∣₂
    fifth = ∣ fst (v (5 , tt)) ∣₂
    read : (U⁺ →∙ Y) → Bool
    read h = fst Reading.character (coHomFun∙ 63 h (SqRed⁺ 61 2 fourth))
    Good : (U⁺ →∙ Y) → Type
    Good h = (view h ≡ view g) × (last h ≡ tag A.change) ×
      Low h v × (coHomFun∙ 63 h fifth ≡ 0ₕ∙ 63) × (read h ≡ false)

    private
      abstract
        select : (i : Bool) → Σ[ b ∈ (U⁺ →∙ K 60) ] fst Reading.character (sq ∣ b ∣₂) ≡ i
        select false = const∙ _ _ , cong (fst Reading.character)
          (cong (SqRed⁺ 61 2) (pres1 (snd (SqRed⁺Hom {A = U⁺} 60 1)))
            ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 61 2))) ∙ pres1 (snd Reading.character)
        select true = m ∘∙ g , cong (fst Reading.character)
          (cong (SqRed⁺ 61 2) (cong (SqRed⁺ 60 1) (fst p) ∙ sym (SqRed⁺-natural 60 1 Reading.project C.augmented)
            ∙ cong (coHomFun∙ 61 Reading.project) ProbeSixthRow.first)
          ∙ sym (SqRed⁺-natural 61 2 Reading.project (SqRed⁺ 60 1 C.m))) ∙ Reading.marked

      module Start (r : I₀.Choice) where
        module D₀ = I₀.With r using (translate; preserves; module For)
        g₀ = D₀.translate g A.change
        b = fst (select (read g₀))
        module Use (a : U⁺ →∙ K 62)
            (correct : (A.x J.+ ∣ Top.s ∘∙ A.change ∣₂) ≡ SqRed⁺ 62 1 ∣ a ∣₂) where
          module R₀ = ProbeStrictUpper.Over.At-map X₃ o₃ ready presented v cu g₀ a b
            using (shift; fourth; fifth)
          h = R₀.shift
          module E = D.Over-map.Along v cu g₀ h (aligned g₀ h refl refl) using (same)

          abstract
            base : coHomFun∙ 60 h ∣ m ∣₂ ≡ coHomFun∙ 60 Reading.project C.augmented
            base = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ fst p
            low : Low h v
            low = base ,
              (fst E.same ∙ D₀.preserves g A.change 46 (16 , refl) ∣ fst (v (0 , tt)) ∣₂ ∙ fst (snd p)) ,
              (fst (snd E.same) ∙ D₀.preserves g A.change 53 (9 , refl) ∣ fst (v (1 , tt)) ∣₂ ∙ fst (snd (snd p))) ,
              (fst (snd (snd E.same)) ∙ D₀.preserves g A.change 55 (7 , refl) ∣ fst (v (2 , tt)) ∣₂ ∙ fst (snd (snd (snd p)))) ,
              (snd (snd (snd E.same)) ∙ D₀.preserves g A.change 60 (2 , refl) ∣ fst (v (3 , tt)) ∣₂ ∙ snd (snd (snd (snd p))))
            clear : coHomFun∙ 63 h fifth ≡ 0ₕ∙ 63
            clear = R₀.fifth ∙ cong (J._+ SqRed⁺ 62 1 ∣ a ∣₂)
              (D₀.For.last v g A.change ∙ correct) ∙ At.red-two U⁺ 63 _
            bit : read h ≡ false
            bit = cong (fst Reading.character)
              (SqRed⁺-natural 61 2 h fourth ∙ cong (SqRed⁺ 61 2) R₀.fourth
                ∙ pres· (snd (SqRed⁺Hom {A = U⁺} 61 2)) (coHomFun∙ 61 g₀ fourth) (SqRed⁺ 60 1 ∣ b ∣₂)
                ∙ cong (J._+ sq ∣ b ∣₂) (sym (SqRed⁺-natural 61 2 g₀ fourth)))
              ∙ pres· (snd Reading.character) (coHomFun∙ 63 g₀ (SqRed⁺ 61 2 fourth)) (sq ∣ b ∣₂)
              ∙ cong (read g₀ B.+_) (snd (select (read g₀))) ∙ repeat (read g₀)
            result : Good h
            result = refl , (λ i x → ProbeStrictTranslation.On.add X₃ o₃ (pin i x) (fst A.change x)) ,
              low , clear , bit

      abstract
        pick : (r : I₀.Choice) (x : fst (H U⁺ 62)) →
          (A.x J.+ ∣ Top.s ∘∙ A.change ∣₂) ≡ SqRed⁺ 62 1 x →
          T.∥ Σ[ h ∈ (U⁺ →∙ Y) ] Good h ∥₁
        pick r = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          λ a e → T.∣ Start.Use.h r a e , Start.Use.result r a e ∣₁

    abstract
      obtain : T.∥ Σ[ h ∈ (U⁺ →∙ Y) ] Good h ∥₁
      obtain = T.rec T.squash₁ (λ r → T.rec T.squash₁ (λ { (x , e) → pick r x e }) A.residual) I₀.exists
