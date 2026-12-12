{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FifthPrimitive where

-- The natural class x⁵ reduced modulo three fails additivity.
-- Two successive restrictions along S² recover the Euler cube.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc)
open import Cubical.Foundations.Path using (compPathr-cancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; snotz; injSuc)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.LoopCoefficient using (triple)
open import StemSeven.CupBinomial using (cube)
open import StemSeven.FifthDerivative
open import StemSeven.TenCoefficient
open import StemSeven.PowerCoefficients
open import StemSeven.SlantReduction
import StemSeven.CubeGenerator as Gen
import StemSeven.CubeSuspension

pow : coHomK 2 → typ T₁₀
pow x = fst D₁₀.op (five x)

private
  SquareZero = (u : S₊ 2) → s u ⌣ₖ s u ≡ 0ₖ 4
  abstract
    vanishes : T.∥ SquareZero ∥₁
    vanishes = T.map funExt⁻ (Iso.fun ST.PathIdTrunc₀Iso
      (isContr→isProp (GroupIsoUnitGroup→isContr
        (invGroupIso (Hⁿ-Sᵐ≅0 3 1 (λ e → snotz (injSuc e)))))
        ST.∣ (λ u → s u ⌣ₖ s u) ∣₂ (0ₕ 4)))

    cut : {A : Type₀} {a : A} (x y : a ≡ a) → x ∙ y ≡ y → x ≡ refl
    cut x y e = sym (compPathr-cancel (sym y) x)
      ∙ cong (_∙ sym y) e ∙ Cubical.Foundations.GroupoidLaws.rCancel y

    single : {A : Type₀} {a : A} (x : a ≡ a) → x ∙ x ≡ refl → x ∙ (x ∙ x) ≡ refl → x ≡ refl
    single x p q = rUnit x ∙ cong (x ∙_) (sym p) ∙ q

    bottom : ((x : coHomK 2) → fst D₆.op (cube x) ≡ refl) → ⊥
    bottom e = ST.elim {B = λ a → a ≡ Gen.c → ⊥}
      (λ _ → isProp→isSet (isPropΠ λ _ → isProp⊥)) use Gen.c refl
      where
      use : (f : Gen.X → coHomK 2) → ST.∣ f ∣₂ ≡ Gen.c → ⊥
      use f p = Gen.survives (subst (λ a → StemSeven.CubeSuspension.Div 6 (Gen.cube a +ₕ Gen.cube a))
        p (exact₆ Gen.X Gen.dimension (λ x → cube (f x) +ₖ cube (f x))
          (λ x → D₆.add (cube (f x)) (cube (f x)) ∙ cong₂ _∙_ (e (f x)) (e (f x)) ∙ sym (rUnit refl))))


  module Cancellation (n : ℕ) (A : Pointed₀) (f : coHomK n → pt A ≡ pt A)
    (add : (x y : coHomK n) → f (x +ₖ y) ≡ f x ∙ f y)
    (kill : (x : coHomK n) → f (triple x) ≡ refl) where
    abstract
      once : (v y w z : coHomK n) → z ≡ (v +ₖ y) +ₖ triple w → f z ≡ f y → f v ≡ refl
      once v y w z p q = cut (f v) (f y)
        (sym (add v y) ∙ rUnit (f (v +ₖ y))
          ∙ cong (f (v +ₖ y) ∙_) (sym (kill w))
          ∙ sym (add (v +ₖ y) (triple w)) ∙ cong f (sym p) ∙ q)

      twice : (v y w z : coHomK n) → z ≡ ((v +ₖ v) +ₖ y) +ₖ triple w → f z ≡ f y → f v ≡ refl
      twice v y w z p q = single (f v) (sym (add v v) ∙ once (v +ₖ v) y w z p q)
        (cong (f v ∙_) (sym (add v v)) ∙ sym (add v (v +ₖ v)) ∙ kill v)

  module L = Cancellation 8 T₉ (fst D₈.op) D₈.add D₈.three
  module H = Cancellation 10 T₁₁ (fst D₁₀.op) D₁₀.add D₁₀.three
  module Step (zero : SquareZero) where
    abstract
      lower : ((x : coHomK 2) → fst D₈.op (four x) ≡ refl) → ⊥
      lower e = bottom λ y → quartic (cube y) λ u →
        L.once (s u ⌣ₖ cube y) (four y) (tail₄ (s u) y) (four (s u +ₖ y))
          (fourth (s u) y (zero u)) (e (s u +ₖ y) ∙ sym (e y))

      test : ((x y : coHomK 2) → pow (x +ₖ y) ≡ pow x ∙ pow y) → ⊥
      test a = lower λ y → quintic (four y) λ u →
        H.twice (s u ⌣ₖ four y) (five y) ((s u +ₖ y) ⌣ₖ tail₄ (s u) y) (five (s u +ₖ y))
          (fifth (s u) y (zero u)) (a (s u) y
             ∙ cong (_∙ pow y) (cong (fst D₁₀.op) (five-zero (s u) (zero u)) ∙ snd D₁₀.op)
             ∙ sym (lUnit (pow y)))

abstract
  impossible : ((x y : coHomK 2) → pow (x +ₖ y) ≡ pow x ∙ pow y) → ⊥
  impossible p = T.rec isProp⊥ (λ z → Step.test z p) vanishes
