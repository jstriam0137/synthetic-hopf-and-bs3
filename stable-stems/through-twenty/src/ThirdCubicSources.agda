{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicSources where

-- The degrees of the three summands are distinct modulo six.
-- In each even degree retain just the inclusion of that summand.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
import Cubical.HITs.SetTruncation as S
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import ThirdCubicInvariant using (module Target)

private module ThirdCubicCoordinates where
  -- Basis elements of the two loop spaces and transport of an invertible
  -- integral multiplier to arbitrary coefficients of bounded exponent.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat using (ℕ; zero; suc)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedRetract)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import CohomologyCoordinates using (Coordinates; transport-coordinates; module With)
  open import StemSeven.WordCoordinates using (encode; connected)
  open import StemSeven.JamesPowers using (quartic; quintic)
  open import JamesThreeLetterProduct using (linear; quadratic; cubic)
  open import NineJamesPowers using (sextic)
  open import SeventhDividedPower using (septic)
  open import EighthDividedPower using (octic)
  open import ThirdCubicProduct using (module Ninth; module W; module Tenth)
  open Ninth renaming (word to ninth)
  open import CircleEleventhPower using (module Eleven)
  open Tenth using () renaming (word to tenth-power)
  open import ThirdCubicExtension using (U; V; X)
  open import DividedCoordinates using (cup)
  open import WordClasses using (module Step)
  import WordClasses
  import SevenColumnsTest
  import CoefficientShift as Shift

  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  import ScalarColumn

  module On (A : AbGroup ℓ-zero) where
    open ScalarColumn.On 0 (isConnectedσ 1 {A = X} (sphereConnected 2)) U A
      public using (by-coefficient)

    private
      abstract
        u₂ : Coordinates 2 linear (EM∙ A 2)
        u₂ = WordClasses.First.linear A 1 (isConnectedRetract 2 (invEq encode) (fst encode) (secEq encode) (isConnectedSubtr 2 1 connected)) linear (λ _ _ → refl)

        u₄ : Coordinates 4 quadratic (EM∙ A 4)
        u₄ = Step.raise A 1 0 linear quadratic (Shift.On.shift 2 0 A (cup 2 2))
          (Shift.On.shifts 2 0 A (cup 2 2)) (λ f w x → With.At.add A 3 f _ _) u₂

        u₆ : Coordinates 6 cubic (EM∙ A 6)
        u₆ = Step.raise A 1 2 quadratic cubic (Shift.On.shift 2 2 A (cup 2 4))
          (Shift.On.shifts 2 2 A (cup 2 4)) (λ f w x → With.At.add A 5 f _ _) u₄

        u₈ : Coordinates 8 quartic (EM∙ A 8)
        u₈ = Step.raise A 1 4 cubic quartic (Shift.On.shift 2 4 A (cup 2 6))
          (Shift.On.shifts 2 4 A (cup 2 6)) (λ f w x → With.At.add A 7 f _ _) u₆

        u₁₀ : Coordinates 10 quintic (EM∙ A 10)
        u₁₀ = Step.raise A 1 6 quartic quintic (Shift.On.shift 2 6 A (cup 2 8))
          (Shift.On.shifts 2 6 A (cup 2 8)) (λ f w x → With.At.add A 9 f _ _) u₈

        u₁₂ : Coordinates 12 sextic (EM∙ A 12)
        u₁₂ = Step.raise A 1 8 quintic sextic (Shift.On.shift 2 8 A (cup 2 10))
          (Shift.On.shifts 2 8 A (cup 2 10)) (λ f w x → With.At.add A 11 f _ _) u₁₀

        u₁₄ : Coordinates 14 septic (EM∙ A 14)
        u₁₄ = Step.raise A 1 10 sextic septic (Shift.On.shift 2 10 A (cup 2 12))
          (Shift.On.shifts 2 10 A (cup 2 12)) (λ f w x → With.At.add A 13 f _ _) u₁₂

        u₁₆ : Coordinates 16 octic (EM∙ A 16)
        u₁₆ = Step.raise A 1 12 septic octic (Shift.On.shift 2 12 A (cup 2 14))
          (Shift.On.shifts 2 12 A (cup 2 14)) (λ f w x → With.At.add A 15 f _ _) u₁₄

        u₁₈ : Coordinates 18 ninth (EM∙ A 18)
        u₁₈ = Step.raise A 1 14 octic ninth (Shift.On.shift 2 14 A (cup 2 16))
          (Shift.On.shifts 2 14 A (cup 2 16)) (λ f w x → With.At.add A 17 f _ _) u₁₆

        u₂₀ : Coordinates 20 tenth-power (EM∙ A 20)
        u₂₀ = Step.raise A 1 16 ninth tenth-power (Shift.On.shift 2 16 A (cup 2 18))
          (Shift.On.shifts 2 16 A (cup 2 18)) (λ f w x → With.At.add A 19 f _ _) u₁₈

        u₂₂ : Coordinates 22 Eleven.word (EM∙ A 22)
        u₂₂ = Step.raise A 1 18 tenth-power Eleven.word (Shift.On.shift 2 18 A (cup 2 20))
          (Shift.On.shifts 2 18 A (cup 2 20)) (λ f w x → With.At.add A 21 f _ _) u₂₀

        v₆ : Coordinates 6 W.linear (EM∙ A 6)
        v₆ = WordClasses.First.linear A 5 SevenColumnsTest.connected W.linear (λ _ _ → refl)

        v₁₂ : Coordinates 12 W.quadratic (EM∙ A 12)
        v₁₂ = Step.raise A 5 4 W.linear W.quadratic (Shift.On.shift 6 4 A (cup 6 6))
          (Shift.On.shifts 6 4 A (cup 6 6)) (λ f w x → With.At.add A 11 f _ _) v₆

        v₁₈ : Coordinates 18 W.cubic (EM∙ A 18)
        v₁₈ = Step.raise A 5 10 W.quadratic W.cubic (Shift.On.shift 6 10 A (cup 6 12))
          (Shift.On.shifts 6 10 A (cup 6 12)) (λ f w x → With.At.add A 17 f _ _) v₁₂

    abstract
      U₂ : Coordinates 2 (linear ∘ fst encode) (EM∙ A 2)
      U₂ = transport-coordinates encode 2 linear (EM∙ A 2) u₂

      U₄ : Coordinates 4 (quadratic ∘ fst encode) (EM∙ A 4)
      U₄ = transport-coordinates encode 4 quadratic (EM∙ A 4) u₄

      U₆ : Coordinates 6 (cubic ∘ fst encode) (EM∙ A 6)
      U₆ = transport-coordinates encode 6 cubic (EM∙ A 6) u₆

      U₈ : Coordinates 8 (quartic ∘ fst encode) (EM∙ A 8)
      U₈ = transport-coordinates encode 8 quartic (EM∙ A 8) u₈

      U₁₀ : Coordinates 10 (quintic ∘ fst encode) (EM∙ A 10)
      U₁₀ = transport-coordinates encode 10 quintic (EM∙ A 10) u₁₀

      U₁₂ : Coordinates 12 (sextic ∘ fst encode) (EM∙ A 12)
      U₁₂ = transport-coordinates encode 12 sextic (EM∙ A 12) u₁₂

      U₁₄ : Coordinates 14 (septic ∘ fst encode) (EM∙ A 14)
      U₁₄ = transport-coordinates encode 14 septic (EM∙ A 14) u₁₄

      U₁₆ : Coordinates 16 (octic ∘ fst encode) (EM∙ A 16)
      U₁₆ = transport-coordinates encode 16 octic (EM∙ A 16) u₁₆

      U₁₈ : Coordinates 18 (ninth ∘ fst encode) (EM∙ A 18)
      U₁₈ = transport-coordinates encode 18 ninth (EM∙ A 18) u₁₈

      U₂₀ : Coordinates 20 (tenth-power ∘ fst encode) (EM∙ A 20)
      U₂₀ = transport-coordinates encode 20 tenth-power (EM∙ A 20) u₂₀

      U₂₂ : Coordinates 22 (Eleven.word ∘ fst encode) (EM∙ A 22)
      U₂₂ = transport-coordinates encode 22 Eleven.word (EM∙ A 22) u₂₂

      V₆ : Coordinates 6 (W.linear ∘ fst Target.encode) (EM∙ A 6)
      V₆ = transport-coordinates Target.encode 6 W.linear (EM∙ A 6) v₆

      V₁₂ : Coordinates 12 (W.quadratic ∘ fst Target.encode) (EM∙ A 12)
      V₁₂ = transport-coordinates Target.encode 12 W.quadratic (EM∙ A 12) v₁₂

      V₁₈ : Coordinates 18 (W.cubic ∘ fst Target.encode) (EM∙ A 18)
      V₁₈ = transport-coordinates Target.encode 18 W.cubic (EM∙ A 18) v₁₈

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import CohomologyCoordinates using (Coordinates; realize; module With)
open import DividedCoordinates using (cup)
open import FiveColumns using (module Summands)
open import ThirdCubicProduct using (module W)
open import ThirdCubicExtension using (U; V; Ix; X; Y)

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
  module B = ThirdCubicCoordinates.On A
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
      isContr (N.H (4 + r)) → At.Z.trivial (4 + r) Y → Input (4 + r)
    left r u c d e = compEquiv (Shift.On.shift 2 r A g , Shift.On.shifts 2 r A g)
      (compEquiv (realize (2 + r) u (X →∙ EM∙ A (4 + r) ∙) ,
        subst (Coordinates (2 + r) u) (sym (With.sphere A 2 (2 + r))) c)
        (compEquiv (_ , At.P.mixed (4 + r) d) (_ , At.Z.first-only (4 + r) e)))
      where g = cup 2 (2 + r)

    right : (r : ℕ) (u : V → coHomK (2 + r)) → Coordinates (2 + r) u (EM∙ A (2 + r)) →
      isContr (N.H (6 + r)) → At.Z.trivial (6 + r) X → Input (6 + r)
    right r u c d e = compEquiv (Shift.On.shift 4 r A g , Shift.On.shifts 4 r A g)
      (compEquiv (realize (2 + r) u (Y →∙ EM∙ A (6 + r) ∙) ,
        subst (Coordinates (2 + r) u) (sym (With.sphere A 4 (2 + r))) c)
        (compEquiv (_ , At.Q.mixed (6 + r) d) (_ , At.Z.second-only (6 + r) e)))
      where g = cup 4 (2 + r)

  initial : isEquiv (S.map (λ (x : EM A 0) (_ : V) (_ : Ix) → x))
  initial = subst isEquiv (funExt (S.elim (λ _ → S.isSetPathImplicit) λ _ → refl))
    (snd (compEquiv (_ , constant refl 0 (isConnectedSubtr 2 5
      (isConnectedPath 7 (sphereConnected 7) _ _)) (hLevelEM A 0))
      (compEquiv (_ , At.P.pure 0 (short 2 0 (isConnectedSubtr 2 1 (sphereConnected 2))))
        (_ , At.Z.first-only 0 (short 4 0 (isConnectedSubtr 2 3 (sphereConnected 4)))))))

  final : isEquiv (S.map (λ (x : EM A 0) (_ : U) → x))
  final = constant refl 0 (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _)) (hLevelEM A 0)

  input₂ : Input 2
  input₂ = compEquiv (sphere 1 (isConnectedSubtr 4 3 (isConnectedPath 7 (sphereConnected 7) _ _)))
    (_ , At.Z.first-only 2 (short 4 2 (isConnectedSubtr 4 1 (sphereConnected 4))))

  input₄ : Input 4
  input₄ = compEquiv (sphere 3 (isConnectedSubtr 6 1 (isConnectedPath 7 (sphereConnected 7) _ _)))
    (_ , At.Z.second-only 4 (vanish 2 2 (N.away 0 1 3 refl)))

  input₆ : Input 6
  input₆ = pure 6 (W.linear ∘ fst Target.encode) B.V₆
    (vanish 2 4 (N.away 0 3 1 refl)) (vanish 4 2 (N.away 0 1 3 refl))

  input₈ : Input 8
  input₈ = left 4 (W.linear ∘ fst Target.encode) B.V₆
    (N.away 1 1 3 refl) (vanish 4 4 (N.away 0 3 1 refl))

  input₁₀ : Input 10
  input₁₀ = right 4 (W.linear ∘ fst Target.encode) B.V₆
    (N.away 1 3 1 refl) (vanish 2 8 (N.away 1 1 3 refl))

  input₁₂ : Input 12
  input₁₂ = pure 12 (W.quadratic ∘ fst Target.encode) B.V₁₂
    (vanish 2 10 (N.away 1 3 1 refl)) (vanish 4 8 (N.away 1 1 3 refl))

  input₁₄ : Input 14
  input₁₄ = left 10 (W.quadratic ∘ fst Target.encode) B.V₁₂
    (N.away 2 1 3 refl) (vanish 4 10 (N.away 1 3 1 refl))

  input₁₆ : Input 16
  input₁₆ = right 10 (W.quadratic ∘ fst Target.encode) B.V₁₂
    (N.away 2 3 1 refl) (vanish 2 14 (N.away 2 1 3 refl))

  input₁₈ : Input 18
  input₁₈ = pure 18 (W.cubic ∘ fst Target.encode) B.V₁₈
    (vanish 2 16 (N.away 2 3 1 refl)) (vanish 4 14 (N.away 2 1 3 refl))

  input₂₀ : Input 20
  input₂₀ = left 16 (W.cubic ∘ fst Target.encode) B.V₁₈
    (N.away 3 1 3 refl) (vanish 4 16 (N.away 2 3 1 refl))

  input₂₂ : Input 22
  input₂₂ = right 16 (W.cubic ∘ fst Target.encode) B.V₁₈
    (N.away 3 3 1 refl) (vanish 2 20 (N.away 3 1 3 refl))

  abstract
    odd₁ : isContr (source 1)
    odd₁ = none 1 (N.away 0 0 4 refl) (short 2 1 (sphereConnected 2)) (short 4 1 (isConnectedSubtr 3 2 (sphereConnected 4)))

    odd₃ : isContr (source 3)
    odd₃ = none 3 (N.away 0 2 2 refl) (vanish 2 1 (N.away 0 0 4 refl)) (short 4 3 (sphereConnected 4))

    odd₅ : isContr (source 5)
    odd₅ = none 5 (N.away 0 4 0 refl) (vanish 2 3 (N.away 0 2 2 refl)) (vanish 4 1 (N.away 0 0 4 refl))

    odd₇ : isContr (source 7)
    odd₇ = none 7 (N.away 1 0 4 refl) (vanish 2 5 (N.away 0 4 0 refl)) (vanish 4 3 (N.away 0 2 2 refl))

    odd₉ : isContr (source 9)
    odd₉ = none 9 (N.away 1 2 2 refl) (vanish 2 7 (N.away 1 0 4 refl)) (vanish 4 5 (N.away 0 4 0 refl))

    odd₁₁ : isContr (source 11)
    odd₁₁ = none 11 (N.away 1 4 0 refl) (vanish 2 9 (N.away 1 2 2 refl)) (vanish 4 7 (N.away 1 0 4 refl))

    odd₁₃ : isContr (source 13)
    odd₁₃ = none 13 (N.away 2 0 4 refl) (vanish 2 11 (N.away 1 4 0 refl)) (vanish 4 9 (N.away 1 2 2 refl))

    odd₁₅ : isContr (source 15)
    odd₁₅ = none 15 (N.away 2 2 2 refl) (vanish 2 13 (N.away 2 0 4 refl)) (vanish 4 11 (N.away 1 4 0 refl))

    odd₁₇ : isContr (source 17)
    odd₁₇ = none 17 (N.away 2 4 0 refl) (vanish 2 15 (N.away 2 2 2 refl)) (vanish 4 13 (N.away 2 0 4 refl))

    odd₁₉ : isContr (source 19)
    odd₁₉ = none 19 (N.away 3 0 4 refl) (vanish 2 17 (N.away 2 4 0 refl)) (vanish 4 15 (N.away 2 2 2 refl))

    odd₂₁ : isContr (source 21)
    odd₂₁ = none 21 (N.away 3 2 2 refl) (vanish 2 19 (N.away 3 0 4 refl)) (vanish 4 17 (N.away 2 4 0 refl))
