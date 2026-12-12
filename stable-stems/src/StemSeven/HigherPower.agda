{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HigherPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.ZCohomology.Base

private
  module HigherAdditive where
    -- For an operation that raises degree by four, the two-variable
    -- difference vanishes by connectivity as soon as the input degree is five.
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
    open import Cubical.Foundations.Path using (compPathr-cancel)
    open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath')
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; lUnitₖ; rUnitₖ)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
    open import StemSeven.BinaryDeloopK using (Additive)

    module _ (k : ℕ) (T : Pointed₀) (level : isOfHLevel ((6 + k) + 5) (typ (Ω T)))
      (f : coHomK-ptd (5 + k) →∙ Ω T) where
      private
        n = 5 + k
        X = coHomK n
        K = coHomK-ptd n
        b = 0ₖ n
        L = typ (Ω T)
        u = fst f

        F G : X → X → L
        F x y = u (x +ₖ y)
        G x y = u x ∙ u y
        right : (x : X) → F x b ≡ G x b
        right x = cong u (rUnitₖ n x) ∙ rUnit (u x) ∙ cong (u x ∙_) (sym (snd f))
        left : (y : X) → F b y ≡ G b y
        left y = cong u (lUnitₖ n y) ∙ lUnit (u y) ∙ cong (_∙ u y) (sym (snd f))
        U V : X → K →∙ Ω T
        U x = (λ y → F x y ∙ sym (G x b)) ,
          cong (_∙ sym (G x b)) (right x) ∙ Cubical.Foundations.GroupoidLaws.rCancel _
        V x = (λ y → G x y ∙ sym (G x b)) , Cubical.Foundations.GroupoidLaws.rCancel _
        small : isOfHLevel 6 (K →∙ Ω T)
        small = isConnected→∙ {A = K} {B = Ω T} (6 + k) 5 (isConnectedKn (4 + k)) level

      abstract
        additive : Additive n T f
        additive x y = sym (compPathr-cancel (G x b) (F x y)) ∙
          cong (λ h → fst h y ∙ G x b) (eq x) ∙ compPathr-cancel (G x b) (G x y)
          where
          eq : (t : X) → U t ≡ V t
          eq t = Tr.elim {B = λ _ → U t ≡ V t} (λ _ → isOfHLevelPath' 5 small _ _)
            (λ p → cong U p ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
              (funExt (λ z → cong (_∙ sym (G b b)) (left z))) ∙ sym (cong V p))
            (fst (isConnectedSubtr' k 5 (isConnectedPath n (isConnectedKn (4 + k)) t b)))

-- Extend the existing first reduced power four more times.
-- All stages after degree five are determined here without further
-- choices of additivity homotopies.
open import Cubical.Foundations.HLevels using (isOfHLevelPlus)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import StemSeven.LoopCoefficient using (triple)
open import StemSeven.PowerCoefficients
open HigherAdditive using (additive)
open import StemSeven.ReducedPower using (ThreeLaw; module With)
open import StemSeven.ReducedPowerLoops using (step)
import StemSeven.BinaryDeloopK as D

private
  abstract
    kill : (T : Pointed₀) (f : coHomK-ptd 9 →∙ Ω T)
      → ((x y : coHomK 9) → fst f (x +ₖ y) ≡ fst f x ∙ fst f y)
      → ((p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl)
      → (x : coHomK 9) → fst f (triple x) ≡ refl
    kill T f a e x = a x (x +ₖ x)
      ∙ cong (fst f x ∙_) (a x x) ∙ e (fst f x)

module On (h : ThreeLaw) where
  p₅ : coHomK-ptd 5 →∙ T₉
  p₅ = raise₉ ∘∙ With.p₅ h
  private
    module A = D.On 5 T₁₀ (isOfHLevelPlus 6 l₁₀) p₅ (additive 0 T₁₀ l₉ p₅)
  open A public renaming (operation to p₆; loops to at-five)
  private
    module B = D.On 6 T₁₁ (isOfHLevelPlus 8 l₁₁) p₆ (additive 1 T₁₁ l₁₀ p₆)
  open B public renaming (operation to p₇; loops to at-six)
  private
    module C = D.On 7 T₁₂ (isOfHLevelPlus 10 l₁₂) p₇ (additive 2 T₁₂ l₁₁ p₇)
  open C public renaming (operation to p₈; loops to at-seven)
  private
    module E = D.On 8 T₁₃ (isOfHLevelPlus 12 l₁₃) p₈ (additive 3 T₁₃ l₁₂ p₈)
  open E public renaming (operation to p₉; loops to at-eight)

  abstract
    add-nine : (x y : coHomK 9) → fst p₉ (x +ₖ y) ≡ fst p₉ x ∙ fst p₉ y
    add-nine = additive 4 T₁₄ l₁₃ p₉

    triple-null : (x : coHomK 9) → fst p₉ (triple x) ≡ refl
    triple-null = kill T₁₄ p₉ add-nine exponent

    agreement : step 5 (step 6 (step 7 (step 8 p₉))) ≡ p₅
    agreement = cong (step 5) (cong (step 6) (cong (step 7)
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt at-eight))
        ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt at-seven))
        ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt at-six))
        ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt at-five)
