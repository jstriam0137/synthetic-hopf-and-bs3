{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicFirst where

-- The pure column in degree twelve detects the first possible
-- class above J₂ on the cubic fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import Cubical.Functions.Embedding
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; EM→ΩEM+1-hom; isHomogeneousEM; isConnectedEM)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as CG
open import FibreCohomology using (assemble)
open import FibrewiseEmbedding using (sections)
open import FiveRestriction using (U)
open import SevenRestriction using (V)
open import CubicColumn using (Map; Agreement; quad; module SR; module Coefficient; module On)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited; sphere)
import FibreObstruction
import LoopSphereClasses

module Domain = LoopSphereClasses.At 2
  (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4)))

open import CohomologyCoordinates using (Coordinates; module With; realize; transport-coordinates)
open import DividedCoordinates using (cup)
open import WordClasses using (module First; module Step)
open import FiveVanish using (connected₄)
open import FiveClasses using (encode)
open import EvenWordSquare using (module Four)
import FourthWordPower as W
import CoefficientShift as Shift
open import SevenRestriction using (u)
import SevenRestriction
open import FiveColumns using (module Summands)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import TorsionSections using (Kills)
import OddJames as O

module Basis (A : AbGroup ℓ-zero) where
  private
    abstract
      one : Coordinates 4 Four.linear (EM∙ A 4)
      one = First.linear A 3 connected₄ Four.linear (λ _ _ → refl)

      two : Coordinates 8 Four.quadratic (EM∙ A 8)
      two = Step.raise A 3 2 Four.linear Four.quadratic (Shift.On.shift 4 2 A (cup 4 4))
        (Shift.On.shifts 4 2 A (cup 4 4)) (λ f w x → With.At.add A 7 f _ _) one

      three : Coordinates 12 W.cubic (EM∙ A 12)
      three = Step.raise A 3 6 Four.quadratic W.cubic (Shift.On.shift 4 6 A (cup 4 8))
        (Shift.On.shifts 4 6 A (cup 4 8)) (λ f w x → With.At.add A 11 f _ _) two

  abstract
    basis : Coordinates 12 (W.cubic ∘ fst encode) (EM∙ A 12)
    basis = transport-coordinates encode 12 W.cubic (EM∙ A 12) three

module At (h : Map) (agree : Agreement h) (A : AbGroup ℓ-zero) where
  private
    module E = SR.Extend A 12
    module N = SevenRestriction.On A
    module Q = Summands V (S₊∙ 4) A 12
    pure : (coHomK-ptd 12 →∙ EM∙ A 12) ≃ S.∥ (V → S₊ 4 → EM A 12) ∥₂
    pure = compEquiv (realize 12 u (EM∙ A 12) , N.twelve)
      (S.map Q.include , Q.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 4 8)) (N.away 0 7 3 refl)))
    C = S.map (E.compare (fst h))

    abstract
      square : (f : coHomK-ptd 12 →∙ EM∙ A 12) →
        C (fst pure f) ≡ realize 12 (W.cubic ∘ fst encode) (EM∙ A 12) f
      square f = cong S.∣_∣₂ (On.Constant.pure A 12 (fst h) (fst f ∘ u))
        ∙ cong (S.map (fst f ∘_)) agree
      inject : Kills (E.compare (fst h)) (λ x → x)
      inject f g p = Iso.fun S.PathIdTrunc₀Iso (isoFunInjective (equivToIso (C ,
        rCancelIsEquiv C (fst pure)
         (subst isEquiv (sym (funExt square)) (Basis.basis A)) (snd pure))) _ _ (cong S.∣_∣₂ p))
    X = S₊∙ 4
    Y = EM A
    Z = Y 12
    z = pt (EM∙ A 12)
    F = fiber (fst h) refl
    B : V → Type₀
    B v = fiber (fst h) v → Z
    K : (v : V) → (S₊ 4 → Z) → B v
    K v f w = E.extend f (fst w)
    D : (v : V) → B v → B v
    D v f w = f w

    abstract
      paths : (f : U → Z) (p r : f ≡ f) → T.∥ p ≡ r ∥₁
      paths f p r = T.map (isoFunInjective i p r) (Iso.fun S.PathIdTrunc₀Iso
        (isContr→isProp (Domain.On.away A 2 2 0 refl) S.∣ Iso.fun i p ∣₂ S.∣ Iso.fun i r ∣₂))
        where
        P : U → Type₀
        P y = f y ≡ f y
        move : (λ (_ : U) → Y 11) ≡ P
        move = funExt λ y → isoToPath (Iso-EM-ΩEM+1 {G = A} 11)
          ∙ cong (λ W → typ (Ω W)) (isHomogeneousEM {G = A} 12 (f y))
        i : Iso (f ≡ f) (U → Y 11)
        i = compIso (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))
          (equivToIso (pathToEquiv (cong (λ H → (x : U) → H x) (sym move))))

      quiet : (x : V → S₊ 4 → Z) (p r : sections K x ≡ sections K x) → T.∥ p ≡ r ∥₁
      quiet x p r = T.map (isoFunInjective ei p r) (paths _ _ _)
        where
        a : Iso ((v : V) → B v) (U → Z)
        a = assemble {Y = Z} (fst h)
        ei : Iso (sections K x ≡ sections K x) (Iso.fun a (sections K x) ≡ Iso.fun a (sections K x))
        ei = equivToIso (cong (Iso.fun a) , Cubical.Functions.Embedding.iso→isEmbedding a (sections K x) (sections K x))

  module Using (j : S₊ 4 → F) (t : (x : S₊ 4) → fst (j x) ≡ toSusp X x)
    (cj : isConnectedFun 8 j) where
    private
      a : S₊ 4 → Z
      a _ = z
      r : B refl → S₊ 4 → Z
      r f x = f (j x)
      ret : (x : S₊ 4 → Z) → r (K refl x) ≡ x
      ret x = funExt λ i → cong (E.extend x) (t i) ∙ E.letter x i
      module L = FibreObstruction.Over 5 B
        (isConnectedSubtr 7 6 (isConnectedPath 13 (sphereConnected 13) _ _)) K
        (λ f → f) D (λ _ _ → refl)
        (λ f g p → inject f g (cong (Iso.fun (assemble {Y = Z} (fst h))) p))
        quiet refl r ret
        (isOfHLevelPrecomposeConnected 6 8 (λ _ → Z , hLevelEM A 12) j cj) a
      start : K refl a ≡ (λ _ → z)
      start = funExt λ w → On.Constant.constant A 12 z (fst w)
      e' = Iso-EM-ΩEM+1 {G = A} 11
      loop : (F → Y 11) → (λ (_ : F) → z) ≡ (λ _ → z)
      loop t = funExt λ x → Iso.fun e' (t x)
      readback : ((λ (_ : F) → z) ≡ (λ _ → z)) → F → Y 11
      readback p x = Iso.inv e' (funExt⁻ p x)
      read-loop : (f : F → Y 11) → readback (cong (D refl) (loop f)) ≡ f
      read-loop f = funExt λ x → Iso.ret e' _

      restrict-loop : (S₊ 4 → Y 11) → (λ (_ : S₊ 4) → z) ≡ (λ _ → z)
      restrict-loop w i x = Iso.fun e' (w x) i

      Goal : B refl → Type₀
      Goal b = (u v : b ≡ b) → cong (r ∘ D refl) u ≡ cong (r ∘ D refl) v →
        T.∥ cong (D refl) u ≡ cong (D refl) v ∥₁

    abstract
      null : (f : F → Y 11) → T.∥ (f) ≡ (λ _ → pt (EM∙ A 11)) ∥₁
      null f = T.rec T.squash₁ (λ p → T.map
        (λ q → sym (read-loop f) ∙ cong readback q ∙ read-loop (λ _ → pt (EM∙ A 11)))
        (subst Goal start L.reduce (loop f) (loop (λ _ → pt (EM∙ A 11)))
          (cong restrict-loop (funExt p))))
        (sphere 4 (λ x → f (j x) ≡ pt (EM∙ A 11)) λ x →
          isConnectedSubtr 5 6 (isConnectedPath 11 (isConnectedEM {G' = A} 11) _ _))
