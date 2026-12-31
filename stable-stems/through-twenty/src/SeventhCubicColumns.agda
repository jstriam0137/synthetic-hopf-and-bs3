{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhCubicColumns where

-- Modulo three all four positive multipliers are units. In each
-- degree compare the unique summand with the corresponding word class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import SeventhCubicSmash using (module Target)
open import SeventhCubicExtension using (U; V; Ix; X; Y)

private module SeventhCubicSources where
  -- The degrees of the three summands are distinct modulo eighteen.
  -- In each even degree retain just the inclusion of that summand.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import CohomologyCoordinates using (Coordinates; realize; module With)
  open import DividedCoordinates using (cup)
  open import FiveColumns using (module Summands)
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
    module N = Target.On A using (H; away; first)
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
        isContr (N.H (8 + r)) → At.Z.trivial (8 + r) Y → Input (8 + r)
      left r u c d e = compEquiv (Shift.On.shift 6 r A g , Shift.On.shifts 6 r A g)
        (compEquiv (realize (2 + r) u (X →∙ EM∙ A (8 + r) ∙) ,
          subst (Coordinates (2 + r) u) (sym (With.sphere A 6 (2 + r))) c)
          (compEquiv (_ , At.P.mixed (8 + r) d) (_ , At.Z.first-only (8 + r) e)))
        where g = cup 6 (2 + r)

    initial : isEquiv (S.map (λ (x : EM A 0) (_ : V) (_ : Ix) → x))
    initial = subst isEquiv (funExt (S.elim (λ _ → S.isSetPathImplicit) λ _ → refl))
      (snd (compEquiv (_ , constant refl 0 (isConnectedSubtr 2 17
        (isConnectedPath 19 (sphereConnected 19) _ _)) (hLevelEM A 0))
        (compEquiv (_ , At.P.pure 0 (short 6 0 (isConnectedSubtr 2 5 (sphereConnected 6))))
          (_ , At.Z.first-only 0 (short 12 0 (isConnectedSubtr 2 11 (sphereConnected 12)))))))

    final : isEquiv (S.map (λ (x : EM A 0) (_ : U) → x))
    final = constant refl 0 (isConnectedSubtr 2 5 (isConnectedPath 7 (sphereConnected 7) _ _)) (hLevelEM A 0)

    input₆ : Input 6
    input₆ = compEquiv (sphere 5 (isConnectedSubtr 8 11 (isConnectedPath 19 (sphereConnected 19) _ _)))
      (_ , At.Z.first-only 6 (short 12 6 (isConnectedSubtr 8 5 (sphereConnected 12))))

    input₁₂ : Input 12
    input₁₂ = compEquiv (sphere 11 (isConnectedSubtr 14 5 (isConnectedPath 19 (sphereConnected 19) _ _)))
      (_ , At.Z.second-only 12 (vanish 6 6 (N.away 0 5 11 refl)))

    input₁₈ : Input 18
    input₁₈ = pure 18 Target.u N.first
      (vanish 6 12 (N.away 0 11 5 refl)) (vanish 12 6 (N.away 0 5 11 refl))

    input₂₄ : Input 24
    input₂₄ = left 16 Target.u N.first
      (N.away 1 5 11 refl) (vanish 12 12 (N.away 0 11 5 refl))

    abstract
      gap₁ : isContr (source 1)
      gap₁ = none 1 (N.away 0 0 16 refl) (short 6 1 (isConnectedSubtr 3 4 (sphereConnected 6)))
        (short 12 1 (isConnectedSubtr 3 10 (sphereConnected 12)))

      gap₂ : isContr (source 2)
      gap₂ = none 2 (N.away 0 1 15 refl) (short 6 2 (isConnectedSubtr 4 3 (sphereConnected 6)))
        (short 12 2 (isConnectedSubtr 4 9 (sphereConnected 12)))

      gap₃ : isContr (source 3)
      gap₃ = none 3 (N.away 0 2 14 refl) (short 6 3 (isConnectedSubtr 5 2 (sphereConnected 6)))
        (short 12 3 (isConnectedSubtr 5 8 (sphereConnected 12)))

      gap₄ : isContr (source 4)
      gap₄ = none 4 (N.away 0 3 13 refl) (short 6 4 (isConnectedSubtr 6 1 (sphereConnected 6)))
        (short 12 4 (isConnectedSubtr 6 7 (sphereConnected 12)))

      gap₅ : isContr (source 5)
      gap₅ = none 5 (N.away 0 4 12 refl) (short 6 5 (isConnectedSubtr 7 0 (sphereConnected 6)))
        (short 12 5 (isConnectedSubtr 7 6 (sphereConnected 12)))

      gap₇ : isContr (source 7)
      gap₇ = none 7 (N.away 0 6 10 refl) (vanish 6 1 (N.away 0 0 16 refl))
        (short 12 7 (isConnectedSubtr 9 4 (sphereConnected 12)))

      gap₈ : isContr (source 8)
      gap₈ = none 8 (N.away 0 7 9 refl) (vanish 6 2 (N.away 0 1 15 refl))
        (short 12 8 (isConnectedSubtr 10 3 (sphereConnected 12)))

      gap₉ : isContr (source 9)
      gap₉ = none 9 (N.away 0 8 8 refl) (vanish 6 3 (N.away 0 2 14 refl))
        (short 12 9 (isConnectedSubtr 11 2 (sphereConnected 12)))

      gap₁₀ : isContr (source 10)
      gap₁₀ = none 10 (N.away 0 9 7 refl) (vanish 6 4 (N.away 0 3 13 refl))
        (short 12 10 (isConnectedSubtr 12 1 (sphereConnected 12)))

      gap₁₁ : isContr (source 11)
      gap₁₁ = none 11 (N.away 0 10 6 refl) (vanish 6 5 (N.away 0 4 12 refl))
        (short 12 11 (isConnectedSubtr 13 0 (sphereConnected 12)))

      gap₁₃ : isContr (source 13)
      gap₁₃ = none 13 (N.away 0 12 4 refl) (vanish 6 7 (N.away 0 6 10 refl))
        (vanish 12 1 (N.away 0 0 16 refl))

      gap₁₄ : isContr (source 14)
      gap₁₄ = none 14 (N.away 0 13 3 refl) (vanish 6 8 (N.away 0 7 9 refl))
        (vanish 12 2 (N.away 0 1 15 refl))

      gap₁₅ : isContr (source 15)
      gap₁₅ = none 15 (N.away 0 14 2 refl) (vanish 6 9 (N.away 0 8 8 refl))
        (vanish 12 3 (N.away 0 2 14 refl))

      gap₁₆ : isContr (source 16)
      gap₁₆ = none 16 (N.away 0 15 1 refl) (vanish 6 10 (N.away 0 9 7 refl))
        (vanish 12 4 (N.away 0 3 13 refl))

      gap₁₇ : isContr (source 17)
      gap₁₇ = none 17 (N.away 0 16 0 refl) (vanish 6 11 (N.away 0 10 6 refl))
        (vanish 12 5 (N.away 0 4 12 refl))

      gap₁₉ : isContr (source 19)
      gap₁₉ = none 19 (N.away 1 0 16 refl) (vanish 6 13 (N.away 0 12 4 refl))
        (vanish 12 7 (N.away 0 6 10 refl))

      gap₂₀ : isContr (source 20)
      gap₂₀ = none 20 (N.away 1 1 15 refl) (vanish 6 14 (N.away 0 13 3 refl))
        (vanish 12 8 (N.away 0 7 9 refl))

      gap₂₁ : isContr (source 21)
      gap₂₁ = none 21 (N.away 1 2 14 refl) (vanish 6 15 (N.away 0 14 2 refl))
        (vanish 12 9 (N.away 0 8 8 refl))

      gap₂₂ : isContr (source 22)
      gap₂₂ = none 22 (N.away 1 3 13 refl) (vanish 6 16 (N.away 0 15 1 refl))
        (vanish 12 10 (N.away 0 9 7 refl))

      gap₂₃ : isContr (source 23)
      gap₂₃ = none 23 (N.away 1 4 12 refl) (vanish 6 17 (N.away 0 16 0 refl))
        (vanish 12 11 (N.away 0 10 6 refl))

      gap₂₅ : isContr (source 25)
      gap₂₅ = none 25 (N.away 1 6 10 refl) (vanish 6 19 (N.away 1 0 16 refl))
        (vanish 12 13 (N.away 0 12 4 refl))

      gap₂₆ : isContr (source 26)
      gap₂₆ = none 26 (N.away 1 7 9 refl) (vanish 6 20 (N.away 1 1 15 refl))
        (vanish 12 14 (N.away 0 13 3 refl))

      gap₂₇ : isContr (source 27)
      gap₂₇ = none 27 (N.away 1 8 8 refl) (vanish 6 21 (N.away 1 2 14 refl))
        (vanish 12 15 (N.away 0 14 2 refl))

      gap₂₈ : isContr (source 28)
      gap₂₈ = none 28 (N.away 1 9 7 refl) (vanish 6 22 (N.away 1 3 13 refl))
        (vanish 12 16 (N.away 0 15 1 refl))

      gap₂₉ : isContr (source 29)
      gap₂₉ = none 29 (N.away 1 10 6 refl) (vanish 6 23 (N.away 1 4 12 refl))
        (vanish 12 17 (N.away 0 16 0 refl))

open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv; isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.James.LoopSuspEquiv as JL
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import StemSeven.TorsionTransfer using (inverse)
open import LoopDetection using (Killed)
open import SevenRestriction using (encode; module Domain)
open import SevenRestriction as Pair using ()
open import SeventhCubicInvariant using (Pairs; Quadratic; James; Agreement; module Word)
open Word using (linear; quadratic)
open import Cubical.Data.Nat using (isSetℕ; _+_; module PlusBis)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import CohomologyCoordinates using (Coordinates; transport-coordinates)
import SeventhCubicExtension

import ScalarColumn
import WordColumns

private
  commute : {A : Type₀} (x y : coHom 6 A) → x ⌣ y ≡ y ⌣ x
  commute {A} x y = gradedComm-⌣ 6 6 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 6 6) refl)
    ∙ transportRefl _

  quartic = Word.power 3

  abstract
    bottom : (x : S₊ 6) → linear (fst encode (toSusp X x)) ≡ T.∣ x ∣ₕ
    bottom x = cong linear (Domain.one x) ∙ rUnitₖ 6 T.∣ x ∣ₕ

module On (p : Pairs) (q : Quadratic p) (h : James) (a : Agreement h)
  (A : AbGroup ℓ-zero) (three : Killed 3 (AbGroup→Group A)) where
  module E = SeventhCubicExtension.On p h A
  module C = E.C using (Below; column)
  private
    module R = SeventhCubicSources.On A
    module B = ScalarColumn.On 4 (isConnectedFunSubtr 8 4 _ (isConnectedσ 5 {A = X} (sphereConnected 6))) U A
      using (by-coefficient)
    module D = WordColumns.At.WithCoefficients 2 commute 3 A three using (coordinates)
    open E.At using (first; second; constant)
    open C using (column)
    open R using (source)
    K : ℕ → Type₀
    K n = coHomK-ptd n →∙ EM∙ A n

    abstract
      basis : (r : ℕ) → Coordinates (Word.degree r) (Word.power r ∘ fst encode) (EM∙ A (Word.degree r))
      basis r = transport-coordinates encode _ (Word.power r) (EM∙ A _) (D.coordinates r)

    at₆ : (f : K 6) → E.At.E.extend 6 (λ x → fst f T.∣ x ∣ₕ) ≡ fst f ∘ linear ∘ fst encode
    at₆ f = isoFunInjective (elim.isIsoPrecompose (toSusp X) 8 (λ _ → EM A 6 , hLevelEM A 6)
      (isConnectedFunSubtr 8 4 _ (isConnectedσ 5 (sphereConnected 6)))) (E.At.E.extend 6 (λ x → fst f T.∣ x ∣ₕ))
      (fst f ∘ linear ∘ fst encode) (funExt λ x → E.At.E.letter 6 (λ y → fst f T.∣ y ∣ₕ) x
        ∙ cong (fst f) (sym (bottom x)))

    at₁₂ : (f : K 12) → E.At.G.extend 12 (λ x → fst f T.∣ x ∣ₕ) ≡ fst f ∘ Pair.u
    at₁₂ f = isoFunInjective (elim.isIsoPrecompose (toSusp Y) 14 (λ _ → EM A 12 , hLevelEM A 12)
      (isConnectedFunSubtr 14 10 _ (isConnectedσ 11 (sphereConnected 12)))) (E.At.G.extend 12 (λ x → fst f T.∣ x ∣ₕ))
      (fst f ∘ Pair.u) (funExt λ x → E.At.G.letter 12 (λ y → fst f T.∣ y ∣ₕ) x
        ∙ cong (fst f) (sym (Pair.letter x)))

    abstract
      off : (k r m : ℕ) → m + (3 + r) ≡ 7 →
        isContr (source (k · 6 + suc r)) → isEquiv (column (k · 6 + suc r))
      off k r m e c = isoToIsEquiv (iso (column (k · 6 + suc r)) (λ _ → fst c)
        (λ _ → isContr→isProp (Domain.On.away A k r m e) _ _) (snd c))

      zero : isEquiv (column 0)
      zero = rCancelIsEquiv (column 0) (S.map (λ (x : EM A 0) (_ : V) (_ : Ix) → x))
        (subst isEquiv (sym (funExt (S.elim (λ _ → S.isSetPathImplicit) λ x →
          cong S.∣_∣₂ (funExt (constant 0 (λ _ → x)))))) R.final) R.initial

      six : isEquiv (column 6)
      six = rCancelIsEquiv (column 6) (fst R.input₆)
        (subst isEquiv (sym (funExt λ (f : K 6) → cong S.∣_∣₂
          (funExt (first 6 (λ _ x → fst f T.∣ x ∣ₕ)) ∙ at₆ f))) (basis 0)) (snd R.input₆)

      twelve : isEquiv (column 12)
      twelve = rCancelIsEquiv (column 12) (fst R.input₁₂)
        (subst isEquiv (sym (funExt λ (f : K 12) → cong S.∣_∣₂
          (funExt (second 12 (λ _ x → fst f T.∣ x ∣ₕ)) ∙ cong (_∘ fst p) (at₁₂ f))
          ∙ cong (S.map (fst f ∘_)) q)) (basis 1)) (snd R.input₁₂)

      eighteen : isEquiv (column 18)
      eighteen = rCancelIsEquiv (column 18) (fst R.input₁₈)
        (subst isEquiv (sym (funExt λ (f : K 18) → cong S.∣_∣₂
          (funExt (constant 18 (fst f ∘ Target.u)))
          ∙ cong (S.map (fst f ∘_)) a)) (basis 2)) (snd R.input₁₈)

      twenty-four : isEquiv (column 24)
      twenty-four = B.by-coefficient 23 3 3 (column 24) (fst R.input₂₄) (quartic ∘ fst encode)
        three (inverse 3 4 1 1 refl) (snd R.input₂₄) (basis 3) λ f →
        cong S.∣_∣₂ (funExt λ w → first 24 (λ v x → fst f (_⌣ₖ_ {n = 6} T.∣ x ∣ₕ (Target.u v))) w
          ∙ funExt⁻ (E.J.E.Product.mixed 16 (linear ∘ fst encode) bottom
            (_⌣ₖ_ {n = 6} {m = 18}) (⌣ₖ-0ₖ 6 18) f (λ _ → Target.u (fst h w))) w)
          ∙ cong (S.map (fst f ∘_)) (cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) a ∙ Word.Even.divided commute 2 (fst encode))

  abstract
    extended : C.Below 29
    extended = (((((((((((((((((((((((((((((zero , off 0 0 4 refl R.gap₁) , off 0 1 3 refl R.gap₂) ,
      off 0 2 2 refl R.gap₃) , off 0 3 1 refl R.gap₄) , off 0 4 0 refl R.gap₅) ,
      six) , off 1 0 4 refl R.gap₇) , off 1 1 3 refl R.gap₈) ,
      off 1 2 2 refl R.gap₉) , off 1 3 1 refl R.gap₁₀) , off 1 4 0 refl R.gap₁₁) ,
      twelve) , off 2 0 4 refl R.gap₁₃) , off 2 1 3 refl R.gap₁₄) ,
      off 2 2 2 refl R.gap₁₅) , off 2 3 1 refl R.gap₁₆) , off 2 4 0 refl R.gap₁₇) ,
      eighteen) , off 3 0 4 refl R.gap₁₉) , off 3 1 3 refl R.gap₂₀) ,
      off 3 2 2 refl R.gap₂₁) , off 3 3 1 refl R.gap₂₂) , off 3 4 0 refl R.gap₂₃) ,
      twenty-four) , off 4 0 4 refl R.gap₂₅) , off 4 1 3 refl R.gap₂₆) ,
      off 4 2 2 refl R.gap₂₇) , off 4 3 1 refl R.gap₂₈) , off 4 4 0 refl R.gap₂₉)
