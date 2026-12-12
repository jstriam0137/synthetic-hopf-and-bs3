{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ReducedPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure

private
  module CrossCorrection where
    -- For a degree-four input and degree-eight output the cross effect
    -- is bilinear. Subtracting the value at the negative input therefore
    -- produces an additive map without choosing a coefficient of the square.
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel; rCancel; assoc; symDistr)
    open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import StemSeven.CrossEffect using (module Four)

    module On (T : Pointed₀) (conn : isConnected 9 (typ (Ω T))) (level : isOfHLevel 10 (typ (Ω T)))
      (u : coHomK-ptd 4 →∙ Ω T) where
      private
        X = coHomK 4
        o = 0ₖ 4
        L = typ (Ω T)
        f = fst u
        n = -ₖ_ {n = 4}
        module A = Four T conn level

        d : X → X → L
        d x y = sym (f x ∙ f y) ∙ f (x +ₖ y)
        h : X → X → X → L
        h x y z = sym (d x y ∙ d x z) ∙ d x (y +ₖ z)

        right : (x : X) → d x o ≡ refl
        right x = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (f x ∙_) (snd u) ∙ sym (rUnit _)) (cong f (rUnitₖ 4 x)) ∙ lCancel _
        swap : (x y : X) → d x y ≡ d y x
        swap x y = cong₂ (λ (p q : L) → sym p ∙ q) (A.commute (f x) (f y)) (cong f (commₖ 4 x y))
        left : (x : X) → d o x ≡ refl
        left x = swap o x ∙ right x

        first : (y z : X) → h o y z ≡ refl
        first y z = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong₂ _∙_ (left y) (left z) ∙ sym (rUnit refl)) (left (y +ₖ z)) ∙ lCancel _
        second : (x z : X) → h x o z ≡ refl
        second x z = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (_∙ d x z) (right x) ∙ sym (lUnit _)) (cong (d x) (lUnitₖ 4 z)) ∙ lCancel _
        third : (x y : X) → h x y o ≡ refl
        third x y = cong₂ (λ (p q : L) → sym p ∙ q)
          (cong (d x y ∙_) (right x) ∙ sym (rUnit _)) (cong (d x) (rUnitₖ 4 y)) ∙ lCancel _

        module V = A.Vanish h first second third

        abstract
          bilinear : (x y z : X) → d x y ∙ d x z ≡ d x (y +ₖ z)
          bilinear x y z = rUnit _ ∙ cong ((d x y ∙ d x z) ∙_) (sym (V.zero x y z))
            ∙ compPathl-cancel _ _

          negative : (x y : X) → d x (n y) ≡ sym (d x y)
          negative x y = sym (compPathl-cancel (sym (d x y)) (d x (n y)))
            ∙ cong (sym (d x y) ∙_) (bilinear x y (n y) ∙ cong (d x) (rCancelₖ 4 y) ∙ right x)
            ∙ sym (rUnit _)

          simultaneous : (x y : X) → d (n x) (n y) ≡ d x y
          simultaneous x y = negative (n x) y ∙ cong sym (swap (n x) y ∙ negative y x) ∙ swap y x

          arithmetic : (a b c e t : L) → ((a ∙ b) ∙ t) ∙ sym ((c ∙ e) ∙ t) ≡ (a ∙ sym c) ∙ (b ∙ sym e)
          arithmetic a b c e t = cong (((a ∙ b) ∙ t) ∙_) (symDistr (c ∙ e) t)
            ∙ assoc _ _ _ ∙ cong (_∙ sym (c ∙ e)) (compPathr-cancel (sym t) (a ∙ b))
            ∙ cong ((a ∙ b) ∙_) (symDistr c e)
            ∙ assoc (a ∙ b) (sym e) (sym c)
            ∙ cong (_∙ sym c) (sym (assoc a b (sym e)))
            ∙ sym (assoc a (b ∙ sym e) (sym c))
            ∙ cong (a ∙_) (A.commute (b ∙ sym e) (sym c))
            ∙ assoc a (sym c) (b ∙ sym e)

      odd : coHomK-ptd 4 →∙ Ω T
      odd = (λ x → f x ∙ sym (f (n x))) , rCancel (f o)

      abstract
        additive : (x y : X) → fst odd (x +ₖ y) ≡ fst odd x ∙ fst odd y
        additive x y = cong₂ (λ p q → p ∙ sym q)
          (sym (compPathl-cancel (f x ∙ f y) (f (x +ₖ y))))
          (cong f (-distrₖ 4 x y)
            ∙ sym (compPathl-cancel (f (n x) ∙ f (n y)) (f (n x +ₖ n y)))
            ∙ cong ((f (n x) ∙ f (n y)) ∙_) (simultaneous x y))
          ∙ arithmetic (f x) (f y) (f (n x)) (f (n y)) (d x y)

-- Start at the reduced cube in degree two. Deloop to degree three,
-- then to degree four. The odd part in degree four deloops once more.
-- The resulting map has exactly the source and target of the first
-- operation in JamesModThreeAdem. This does not prove the Adem law.
open import Cubical.Foundations.GroupoidLaws using (rUnit)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import StemSeven.JamesModThree using (module Nine)
open import StemSeven.CupBinomial using (cube; mixed; expand)
open import StemSeven.CubeReduction using (Y; op; add; three)
open import StemSeven.BinaryDeloopK using (Additive)
import StemSeven.BinaryDeloopK as D
import StemSeven.CrossEffect as Cross

eight = Ω Y
seven = Ω eight
six = Ω seven

private
  c₈ : isConnected 9 (typ eight)
  c₈ = isConnectedPath 9 Nine.connected _ _
  l₈ : isOfHLevel 10 (typ eight)
  l₈ = isOfHLevelPath' 10 Nine.truncated _ _
  c₇ : isConnected 8 (typ seven)
  c₇ = isConnectedPath 8 c₈ _ _
  l₇ : isOfHLevel 9 (typ seven)
  l₇ = isOfHLevelPath' 9 l₈ _ _

p₂ : coHomK-ptd 2 →∙ six
p₂ = (λ x → fst op (cube x)) , cong (fst op) (0ₖ-⌣ₖ 2 4 (0ₖ 2 ⌣ₖ 0ₖ 2)) ∙ snd op

abstract
  additive₂ : Additive 2 seven p₂
  additive₂ x y = cong (fst op) (expand x y) ∙ add (cube x +ₖ cube y) _
    ∙ cong₂ _∙_ (add (cube x) (cube y)) (three (mixed x y))
    ∙ sym (rUnit _)

private module A = D.On 2 seven l₇ p₂ additive₂
open A public renaming (operation to p₃; loops to at-two)

ThreeLaw = Additive 3 eight p₃

abstract
  additive₃ : PT.∥ ThreeLaw ∥₁
  additive₃ = Cross.Three.additive eight c₇ l₇ p₃

module With (h : ThreeLaw) where
  private
    module B = D.On 3 eight (isOfHLevelPlus 2 l₈) p₃ h
    module C = CrossCorrection.On Y c₈ l₈ B.operation
    module E = D.On 4 Y (isOfHLevelPlus 4 Nine.truncated) C.odd C.additive
  open B public renaming (operation to p₄; loops to at-three)
  open C public using (odd; additive)
  open E public renaming (operation to p₅; loops to at-four)

  operation : coHomK 5 → Nine.Z
  operation = fst p₅
