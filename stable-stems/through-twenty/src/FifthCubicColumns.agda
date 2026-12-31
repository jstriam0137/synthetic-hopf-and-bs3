{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthCubicColumns where

-- Modulo three all six positive multipliers are units. In each
-- degree compare the unique summand with the corresponding word class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.SetTruncation as S
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)

private module FifthCubicSources where
  -- The degrees of the three summands are distinct modulo twelve.
  -- In each even degree retain just the inclusion of that summand.

  private module FifthCubicCoordinates where
    -- Basis elements of the two loop spaces and transport of an invertible
    -- integral multiplier to arbitrary coefficients of bounded exponent.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Nat using (ℕ; zero; suc)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
    open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
    open import CohomologyCoordinates using (Coordinates; transport-coordinates; module With)
    open import FiveVanish using (connected₄)
    open import FiveClasses using (encode)
    open import EvenWordSquare using (module Four)
    open Four using (linear; quadratic)
    open import FourthWordPower using (cubic; quartic)
    open import FifthCubicSquare using (sixth)
    open import FifthWordPower using (quintic)
    open import FifthCubicExtension using (U; V; X)
    open import DividedCoordinates using (cup)
    open import WordClasses using (module Step)
    import WordClasses
    import CoefficientShift as Shift

    open import Cubical.HITs.Sn using (sphereConnected)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
    import ScalarColumn

    module On (A : AbGroup ℓ-zero) where
      open ScalarColumn.On 2 (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = X} (sphereConnected 4))) U A
        public using (by-coefficient)

      private
        abstract
          u₄ : Coordinates 4 linear (EM∙ A 4)
          u₄ = WordClasses.First.linear A 3 connected₄ linear (λ _ _ → refl)

          u₈ : Coordinates 8 quadratic (EM∙ A 8)
          u₈ = Step.raise A 3 2 linear quadratic (Shift.On.shift 4 2 A (cup 4 4))
            (Shift.On.shifts 4 2 A (cup 4 4)) (λ f w x → With.At.add A 7 f _ _) u₄

          u₁₂ : Coordinates 12 cubic (EM∙ A 12)
          u₁₂ = Step.raise A 3 6 quadratic cubic (Shift.On.shift 4 6 A (cup 4 8))
            (Shift.On.shifts 4 6 A (cup 4 8)) (λ f w x → With.At.add A 11 f _ _) u₈

          u₁₆ : Coordinates 16 quartic (EM∙ A 16)
          u₁₆ = Step.raise A 3 10 cubic quartic (Shift.On.shift 4 10 A (cup 4 12))
            (Shift.On.shifts 4 10 A (cup 4 12)) (λ f w x → With.At.add A 15 f _ _) u₁₂

          u₂₀ : Coordinates 20 quintic (EM∙ A 20)
          u₂₀ = Step.raise A 3 14 quartic quintic (Shift.On.shift 4 14 A (cup 4 16))
            (Shift.On.shifts 4 14 A (cup 4 16)) (λ f w x → With.At.add A 19 f _ _) u₁₆

          u₂₄ : Coordinates 24 sixth (EM∙ A 24)
          u₂₄ = Step.raise A 3 18 quintic sixth (Shift.On.shift 4 18 A (cup 4 20))
            (Shift.On.shifts 4 18 A (cup 4 20)) (λ f w x → With.At.add A 23 f _ _) u₂₀

      abstract
        U₄ : Coordinates 4 (linear ∘ fst encode) (EM∙ A 4)
        U₄ = transport-coordinates encode 4 linear (EM∙ A 4) u₄

        U₈ : Coordinates 8 (quadratic ∘ fst encode) (EM∙ A 8)
        U₈ = transport-coordinates encode 8 quadratic (EM∙ A 8) u₈

        U₁₂ : Coordinates 12 (cubic ∘ fst encode) (EM∙ A 12)
        U₁₂ = transport-coordinates encode 12 cubic (EM∙ A 12) u₁₂

        U₁₆ : Coordinates 16 (quartic ∘ fst encode) (EM∙ A 16)
        U₁₆ = transport-coordinates encode 16 quartic (EM∙ A 16) u₁₆

        U₂₀ : Coordinates 20 (quintic ∘ fst encode) (EM∙ A 20)
        U₂₀ = transport-coordinates encode 20 quintic (EM∙ A 20) u₂₀

        U₂₄ : Coordinates 24 (sixth ∘ fst encode) (EM∙ A 24)
        U₂₄ = transport-coordinates encode 24 sixth (EM∙ A 24) u₂₄

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  import Cubical.HITs.Truncation as T
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import CohomologyCoordinates using (Coordinates; transport-coordinates; realize; module With)
  open import DividedCoordinates using (cup)
  open import FiveColumns using (module Summands)
  import SevenRestriction as Target
  open import FifthCubicExtension using (U; V; Ix; X; Y)

  open import JamesFourthSix using (second; commute₁₂) renaming (module Q to W)
  open import LoopDetection using (Killed)
  import WordColumns
  import WedgeColumns
  import CoefficientShift as Shift
  import BottomCoordinate

  private
    constant : {B D : Type₀} (b : B) (n : ℕ) → isConnected (2 + n) B → isOfHLevel (2 + n) D →
      isEquiv (S.map (λ (x : D) (_ : B) → x))
    constant {B} {D} b n c e = isoToIsEquiv (S.setTruncIso (iso (λ x _ → x)
      (λ f → f b) (λ f → funExt λ v → cong (T.rec e f) (isContr→isProp c T.∣ b ∣ₕ T.∣ v ∣ₕ))
      (λ _ → refl)))

  module On (A : AbGroup ℓ-zero) where
    module B = FifthCubicCoordinates.On A
    module N = Target.On A
    module At (n : ℕ) where
      module Z = WedgeColumns.On V X Y A n
      module P = Summands V X A n
      module Q = Summands V Y A n

    source : ℕ → Type₀
    source n = S.∥ (V → Ix → EM A n) ∥₂
    Input : ℕ → Type₀
    Input n = (coHomK-ptd n →∙ EM∙ A n) ≃ source n

    private
      short : (d n : ℕ) → isConnected (2 + n) (S₊ d) → At.Z.trivial n (S₊∙ d)
      short d n c = S.∣ (λ _ → const∙ _ _) ∣₂ , S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong S.∣_∣₂ (funExt λ v → →∙Homogeneous≡ (isHomogeneousEM {G = A} n) (funExt λ x →
          sym (snd (g v)) ∙ cong (T.rec (hLevelEM A n) (fst (g v)))
            (isContr→isProp c T.∣ pt (S₊∙ d) ∣ₕ T.∣ x ∣ₕ)))

      vanish : (d n : ℕ) → isContr (N.H n) → At.Z.trivial (d + n) (S₊∙ d)
      vanish d n = subst (λ Z → isContr S.∥ (V → typ Z) ∥₂) (sym (With.sphere A d n))

      sphere : (n : ℕ) → isConnected (3 + n) V →
        (coHomK-ptd (suc n) →∙ EM∙ A (suc n)) ≃ S.∥ (V → S₊ (suc n) → EM A (suc n)) ∥₂
      sphere n c = compEquiv (realize (suc n) T.∣_∣ₕ (EM∙ A (suc n)) ,
          BottomCoordinate.On.At.read n A (idfun _) (isConnectedId {n = 3 + n}) T.∣_∣ₕ (λ _ → refl))
        (_ , constant refl (suc n) c (isOfHLevelΠ (3 + n) (λ _ → hLevelEM A (suc n))))

      none : (n : ℕ) → isContr (N.H n) → At.Z.trivial n X → At.Z.trivial n Y → isContr (source n)
      none n c d e = isOfHLevelRespectEquiv 0
        (compEquiv (_ , At.P.pure n d) (_ , At.Z.first-only n e)) c

      pure : (n : ℕ) (u : V → coHomK n) → Coordinates n u (EM∙ A n) →
        At.Z.trivial n X → At.Z.trivial n Y → Input n
      pure n u c d e = compEquiv (realize n u (EM∙ A n) , c)
        (compEquiv (_ , At.P.pure n d) (_ , At.Z.first-only n e))

      left : (r : ℕ) (u : V → coHomK (2 + r)) → Coordinates (2 + r) u (EM∙ A (2 + r)) →
        isContr (N.H (6 + r)) → At.Z.trivial (6 + r) Y → Input (6 + r)
      left r u c d e = compEquiv (Shift.On.shift 4 r A g , Shift.On.shifts 4 r A g)
        (compEquiv (realize (2 + r) u (X →∙ EM∙ A (6 + r) ∙) ,
          subst (Coordinates (2 + r) u) (sym (With.sphere A 4 (2 + r))) c)
          (compEquiv (_ , At.P.mixed (6 + r) d) (_ , At.Z.first-only (6 + r) e)))
        where g = cup 4 (2 + r)

      right : (r : ℕ) (u : V → coHomK (2 + r)) → Coordinates (2 + r) u (EM∙ A (2 + r)) →
        isContr (N.H (10 + r)) → At.Z.trivial (10 + r) X → Input (10 + r)
      right r u c d e = compEquiv (Shift.On.shift 8 r A g , Shift.On.shifts 8 r A g)
        (compEquiv (realize (2 + r) u (Y →∙ EM∙ A (10 + r) ∙) ,
          subst (Coordinates (2 + r) u) (sym (With.sphere A 8 (2 + r))) c)
          (compEquiv (_ , At.Q.mixed (10 + r) d) (_ , At.Z.second-only (10 + r) e)))
        where g = cup 8 (2 + r)

    initial : isEquiv (S.map (λ (x : EM A 0) (_ : V) (_ : Ix) → x))
    initial = subst isEquiv (funExt (S.elim (λ _ → S.isSetPathImplicit) λ _ → refl))
      (snd (compEquiv (_ , constant refl 0 (isConnectedSubtr 2 11
        (isConnectedPath 13 (sphereConnected 13) _ _)) (hLevelEM A 0))
        (compEquiv (_ , At.P.pure 0 (short 4 0 (isConnectedSubtr 2 3 (sphereConnected 4))))
          (_ , At.Z.first-only 0 (short 8 0 (isConnectedSubtr 2 7 (sphereConnected 8)))))))

    final : isEquiv (S.map (λ (x : EM A 0) (_ : U) → x))
    final = constant refl 0 (isConnectedSubtr 2 3 (isConnectedPath 5 (sphereConnected 5) _ _)) (hLevelEM A 0)

    input₄ : Input 4
    input₄ = compEquiv (sphere 3 (isConnectedSubtr 6 7 (isConnectedPath 13 (sphereConnected 13) _ _)))
      (_ , At.Z.first-only 4 (short 8 4 (isConnectedSubtr 6 3 (sphereConnected 8))))

    input₈ : Input 8
    input₈ = compEquiv (sphere 7 (isConnectedSubtr 10 3 (isConnectedPath 13 (sphereConnected 13) _ _)))
      (_ , At.Z.second-only 8 (vanish 4 4 (N.away 0 3 7 refl)))

    input₁₂ : Input 12
    input₁₂ = pure 12 Target.u N.twelve
      (vanish 4 8 (N.away 0 7 3 refl)) (vanish 8 4 (N.away 0 3 7 refl))

    input₁₆ : Input 16
    input₁₆ = left 10 Target.u N.twelve
      (N.away 1 3 7 refl) (vanish 8 8 (N.away 0 7 3 refl))

    input₂₄ : Killed 3 (AbGroup→Group A) → Input 24
    input₂₄ three = pure 24 second
      (transport-coordinates Target.Target.encode 24 W.quadratic (EM∙ A 24)
        (WordColumns.At.WithCoefficients.coordinates 8 commute₁₂ 3 A three 1))
      (vanish 4 20 (N.away 1 7 3 refl)) (vanish 8 16 (N.away 1 3 7 refl))

    input₂₀ : Input 20
    input₂₀ = right 10 Target.u N.twelve
      (N.away 1 7 3 refl) (vanish 4 16 (N.away 1 3 7 refl))

    abstract
      gap₁ : isContr (source 1)
      gap₁ = none 1 (N.away 0 0 10 refl) (short 4 1 (isConnectedSubtr 3 2 (sphereConnected 4))) (short 8 1 (isConnectedSubtr 3 6 (sphereConnected 8)))

      gap₂ : isContr (source 2)
      gap₂ = none 2 (N.away 0 1 9 refl) (short 4 2 (isConnectedSubtr 4 1 (sphereConnected 4))) (short 8 2 (isConnectedSubtr 4 5 (sphereConnected 8)))

      gap₃ : isContr (source 3)
      gap₃ = none 3 (N.away 0 2 8 refl) (short 4 3 (isConnectedSubtr 5 0 (sphereConnected 4))) (short 8 3 (isConnectedSubtr 5 4 (sphereConnected 8)))

      gap₅ : isContr (source 5)
      gap₅ = none 5 (N.away 0 4 6 refl) (vanish 4 1 (N.away 0 0 10 refl)) (short 8 5 (isConnectedSubtr 7 2 (sphereConnected 8)))

      gap₆ : isContr (source 6)
      gap₆ = none 6 (N.away 0 5 5 refl) (vanish 4 2 (N.away 0 1 9 refl)) (short 8 6 (isConnectedSubtr 8 1 (sphereConnected 8)))

      gap₇ : isContr (source 7)
      gap₇ = none 7 (N.away 0 6 4 refl) (vanish 4 3 (N.away 0 2 8 refl)) (short 8 7 (isConnectedSubtr 9 0 (sphereConnected 8)))

      gap₉ : isContr (source 9)
      gap₉ = none 9 (N.away 0 8 2 refl) (vanish 4 5 (N.away 0 4 6 refl)) (vanish 8 1 (N.away 0 0 10 refl))

      gap₁₀ : isContr (source 10)
      gap₁₀ = none 10 (N.away 0 9 1 refl) (vanish 4 6 (N.away 0 5 5 refl)) (vanish 8 2 (N.away 0 1 9 refl))

      gap₁₁ : isContr (source 11)
      gap₁₁ = none 11 (N.away 0 10 0 refl) (vanish 4 7 (N.away 0 6 4 refl)) (vanish 8 3 (N.away 0 2 8 refl))

      gap₁₃ : isContr (source 13)
      gap₁₃ = none 13 (N.away 1 0 10 refl) (vanish 4 9 (N.away 0 8 2 refl)) (vanish 8 5 (N.away 0 4 6 refl))

      gap₁₄ : isContr (source 14)
      gap₁₄ = none 14 (N.away 1 1 9 refl) (vanish 4 10 (N.away 0 9 1 refl)) (vanish 8 6 (N.away 0 5 5 refl))

      gap₁₅ : isContr (source 15)
      gap₁₅ = none 15 (N.away 1 2 8 refl) (vanish 4 11 (N.away 0 10 0 refl)) (vanish 8 7 (N.away 0 6 4 refl))

      gap₁₇ : isContr (source 17)
      gap₁₇ = none 17 (N.away 1 4 6 refl) (vanish 4 13 (N.away 1 0 10 refl)) (vanish 8 9 (N.away 0 8 2 refl))

      gap₁₈ : isContr (source 18)
      gap₁₈ = none 18 (N.away 1 5 5 refl) (vanish 4 14 (N.away 1 1 9 refl)) (vanish 8 10 (N.away 0 9 1 refl))

      gap₁₉ : isContr (source 19)
      gap₁₉ = none 19 (N.away 1 6 4 refl) (vanish 4 15 (N.away 1 2 8 refl)) (vanish 8 11 (N.away 0 10 0 refl))

      gap₂₁ : isContr (source 21)
      gap₂₁ = none 21 (N.away 1 8 2 refl) (vanish 4 17 (N.away 1 4 6 refl)) (vanish 8 13 (N.away 1 0 10 refl))

      gap₂₂ : isContr (source 22)
      gap₂₂ = none 22 (N.away 1 9 1 refl) (vanish 4 18 (N.away 1 5 5 refl)) (vanish 8 14 (N.away 1 1 9 refl))

      gap₂₃ : isContr (source 23)
      gap₂₃ = none 23 (N.away 1 10 0 refl) (vanish 4 19 (N.away 1 6 4 refl)) (vanish 8 15 (N.away 1 2 8 refl))

      gap₂₅ : isContr (source 25)
      gap₂₅ = none 25 (N.away 2 0 10 refl) (vanish 4 21 (N.away 1 8 2 refl)) (vanish 8 17 (N.away 1 4 6 refl))

      gap₂₆ : isContr (source 26)
      gap₂₆ = none 26 (N.away 2 1 9 refl) (vanish 4 22 (N.away 1 9 1 refl)) (vanish 8 18 (N.away 1 5 5 refl))

      gap₂₇ : isContr (source 27)
      gap₂₇ = none 27 (N.away 2 2 8 refl) (vanish 4 23 (N.away 1 10 0 refl)) (vanish 8 19 (N.away 1 6 4 refl))

open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv; isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as T
import Cubical.HITs.James.LoopSuspEquiv as JL
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import StemSeven.TorsionTransfer using (inverse)
open import LoopDetection using (Killed)
open import FiveClasses using (encode)
open import StemSeven.JamesPowers using (mul)
open import EvenWordSquare using (module Four)
open Four using (linear; quadratic)
open import FourthWordPower using (cubic; quartic; fourth)
open import FifthWordPower using (quintic)
open import FifthCubicInvariant using (Pairs; Normalized; James; Agreement)
import SevenRestriction as Target
import FiveVanishNine as Eighth
import FiveVanish
open import FifthCubicExtension using (U; V; Ix; X; Y)
open import CohomologyCoordinates using (realize)
import FifthCubicProduct
open import JamesFourthSix using () renaming (second to D₂)
import FifthCubicSquare as Sq
import FifthCubicExtension

import OddJames
import LoopSphereClasses
private
  module Base = LoopSphereClasses.At 2 (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = X} (sphereConnected 4)))
  abstract
    bottom : (x : S₊ 4) → linear (fst encode (toSusp X x)) ≡ T.∣ x ∣ₕ
    bottom x = cong linear (cong (λ c → fst (JL.ΩΣ≃J X c) (toSusp X x))
      (isPropIsContr (isConnectedSubtr 2 3 (sphereConnected 4))
        (isConnectedSubtr' 3 2 (sphereConnected 4))) ∙ Base.one x) ∙ rUnitₖ 4 T.∣ x ∣ₕ

module On (p : Pairs) (q : Normalized p) (h : James) (a : Agreement h)
  (A : AbGroup ℓ-zero) (three : Killed 3 (AbGroup→Group A)) where
  module E = FifthCubicExtension.On p h A
  module C = E.C
  private
    module R = FifthCubicSources.On A
    module B = R.B
    open E.At using (first; second; constant)
    open C using (column)
    open R using (source)
    K : ℕ → Type₀
    K n = coHomK-ptd n →∙ EM∙ A n

    at₄ : (f : K 4) → E.At.E.extend 4 (λ x → fst f T.∣ x ∣ₕ) ≡ fst f ∘ linear ∘ fst encode
    at₄ f = isoFunInjective (elim.isIsoPrecompose (toSusp X) 6 (λ _ → EM A 4 , hLevelEM A 4)
      (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 (sphereConnected 4)))) (E.At.E.extend 4 (λ x → fst f T.∣ x ∣ₕ))
      (fst f ∘ linear ∘ fst encode) (funExt λ x → E.At.E.letter 4 (λ y → fst f T.∣ y ∣ₕ) x
        ∙ cong (fst f) (sym (bottom x)))

    at₈ : (f : K 8) → E.At.G.extend 8 (λ x → fst f T.∣ x ∣ₕ) ≡ fst f ∘ Eighth.u
    at₈ f = isoFunInjective (elim.isIsoPrecompose (toSusp Y) 10 (λ _ → EM A 8 , hLevelEM A 8)
      (isConnectedFunSubtr 10 6 _ (isConnectedσ 7 (sphereConnected 8)))) (E.At.G.extend 8 (λ x → fst f T.∣ x ∣ₕ))
      (fst f ∘ Eighth.u) (funExt λ x → E.At.G.letter 8 (λ y → fst f T.∣ y ∣ₕ) x
        ∙ cong (fst f) (sym (Eighth.letter x)))

    abstract
      odd : (n : ℕ) → isContr (source (suc (n · 2))) → isEquiv (column (suc (n · 2)))
      odd n c = isoToIsEquiv (iso (column (suc (n · 2))) (λ _ → fst c)
        (λ _ → isContr→isProp (OddJames.On.five A n) _ _) (snd c))

      other : (n : ℕ) → isContr (source (suc (suc (n · 4)))) → isEquiv (column (suc (suc (n · 4))))
      other n c = isoToIsEquiv (iso (column (suc (suc (n · 4)))) (λ _ → fst c)
        (λ _ → isContr→isProp (FiveVanish.On.degree A n) _ _) (snd c))

      zero : isEquiv (column 0)
      zero = rCancelIsEquiv (column 0) (S.map (λ (x : EM A 0) (_ : V) (_ : Ix) → x))
        (subst isEquiv (sym (funExt (S.elim (λ _ → S.isSetPathImplicit) λ x →
          cong S.∣_∣₂ (funExt (constant 0 (λ _ → x)))))) R.final) R.initial

      four : isEquiv (column 4)
      four = rCancelIsEquiv (column 4) (fst R.input₄)
        (subst isEquiv (sym (funExt λ (f : K 4) → cong S.∣_∣₂
          (funExt (first 4 (λ _ x → fst f T.∣ x ∣ₕ)) ∙ at₄ f))) B.U₄) (snd R.input₄)

      eight : isEquiv (column 8)
      eight = rCancelIsEquiv (column 8) (fst R.input₈)
        (subst isEquiv (sym (funExt λ (f : K 8) → cong S.∣_∣₂
          (funExt (second 8 (λ _ x → fst f T.∣ x ∣ₕ)) ∙ cong (_∘ fst p) (at₈ f))
          ∙ cong (S.map (fst f ∘_)) q)) B.U₈) (snd R.input₈)

      twelve : isEquiv (column 12)
      twelve = rCancelIsEquiv (column 12) (fst R.input₁₂)
        (subst isEquiv (sym (funExt λ (f : K 12) → cong S.∣_∣₂
          (funExt (constant 12 (fst f ∘ Target.u)))
          ∙ cong (S.map (fst f ∘_)) a)) B.U₁₂) (snd R.input₁₂)

      sixteen : isEquiv (column 16)
      sixteen = B.by-coefficient 15 3 3 (column 16) (fst R.input₁₆) (quartic ∘ fst encode)
        three (inverse 3 4 1 1 refl) (snd R.input₁₆) B.U₁₆ λ f →
        cong S.∣_∣₂ (funExt λ w → first 16 (λ v x → fst f (_⌣ₖ_ {n = 4} T.∣ x ∣ₕ (Target.u v))) w
          ∙ funExt⁻ (E.J.E.Product.mixed 10 (linear ∘ fst encode) bottom
            (_⌣ₖ_ {n = 4} {m = 12}) (⌣ₖ-0ₖ 4 12) f (λ _ → Target.u (fst h w))) w)
          ∙ cong (S.map (fst f ∘_)) (cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) a ∙ fourth (fst encode))

      twenty : isEquiv (column 20)
      twenty = B.by-coefficient 19 9 3 (column 20) (fst R.input₂₀) (quintic ∘ fst encode)
        three (inverse 3 10 1 3 refl) (snd R.input₂₀) B.U₂₀ λ f →
        cong S.∣_∣₂ (funExt λ w → second 20 (λ v x → fst f (_⌣ₖ_ {n = 8} T.∣ x ∣ₕ (Target.u v))) w
          ∙ funExt⁻ (E.F.E.Product.mixed 10 Eighth.u Eighth.letter
            (_⌣ₖ_ {n = 8} {m = 12}) (⌣ₖ-0ₖ 8 12) f (λ _ → Target.u (fst h w))) (fst p w))
          ∙ cong (S.map (fst f ∘_)) (cong₂ _⌣_ q a ∙ FifthCubicProduct.product)

      twenty-four : isEquiv (column 24)
      twenty-four = B.by-coefficient 23 9 3 (column 24) (fst (R.input₂₄ three)) (Sq.sixth ∘ fst encode)
        three (inverse 3 10 1 3 refl) (snd (R.input₂₄ three)) B.U₂₄ λ f →
        cong S.∣_∣₂ (funExt (constant 24 (fst f ∘ D₂)))
          ∙ cong (S.map (fst f ∘_)) (Sq.formula h a)

  abstract
    below : C.Below 20
    below = ((((((((((((((((((((zero , odd 0 R.gap₁) , other 0 R.gap₂) , odd 1 R.gap₃) , four) ,
      odd 2 R.gap₅) , other 1 R.gap₆) , odd 3 R.gap₇) , eight) ,
      odd 4 R.gap₉) , other 2 R.gap₁₀) , odd 5 R.gap₁₁) , twelve) ,
      odd 6 R.gap₁₃) , other 3 R.gap₁₄) , odd 7 R.gap₁₅) , sixteen) ,
      odd 8 R.gap₁₇) , other 4 R.gap₁₈) , odd 9 R.gap₁₉) , twenty)

    through : C.Below 21
    through = below , odd 10 R.gap₂₁

    extended : C.Below 23
    extended = (through , other 5 R.gap₂₂) , odd 11 R.gap₂₃

    through-twenty-four : C.Below 24
    through-twenty-four = extended , twenty-four

    through-twenty-seven : C.Below 27
    through-twenty-seven = ((through-twenty-four , odd 12 R.gap₂₅) , other 6 R.gap₂₆) , odd 13 R.gap₂₇
