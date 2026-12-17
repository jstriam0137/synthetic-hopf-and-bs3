{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhProjective where

-- The extensions over the even-dimensional cells use the even
-- homotopy groups of S³. The odd groups kill differences between
-- two choices having the same restriction to the projective line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; rUnit)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.ProjectiveExtension using (module CP; L; E; obs; basis; power; extend; extend')
open import StemSeven.ProjectiveThree using (power-times)
open import StemSeven.ProjectiveCollapse using (step)
open import StemSeven.ProjectiveAddition using (add; scale; zero)
open import StemSeven.CircleExponents using (Exponent)
import StemSeven.ProjectiveThree as Three
import SeventhDetectionCup as Cup

G = π'Gr 13 (S₊∙ 3)

bottom : CP.HP 1 → CP.HP 6
bottom z = CP.inclusion 5 (CP.inclusion 4 (CP.inclusion 3 (Three.bottom z)))

line : CP.HP 1 → L
line = power 2 ∘ power 15 ∘ power 2 ∘ power 24 ∘ basis

Result = Σ[ g ∈ (CP.HP 6 → L) ] ((z : CP.HP 1) → g (bottom z) ≡ line z)

private
  module H = GroupStr (snd G)
  open IsGroupHom
  three = power 24 ∘ basis
  four = power 2 ∘ three
  five = power 15 ∘ four

  abstract
    good : Cup.Good line
    good = Cup.raise 2 snotz five (Cup.raise 15 snotz four
      (Cup.raise 2 snotz three (Cup.raise 24 snotz basis Cup.initial)))

abstract
  construct : E 3 2 → E 4 15 → E 5 2 → T.∥ Result ∥₁
  construct eight ten twelve = T.rec T.squash₁ (λ { (f , p) →
    T.rec T.squash₁ (λ { (g , q) →
      T.rec T.squash₁ (λ { (h , r) → T.map (λ { (j , s) → j , λ z →
        s (CP.inclusion 4 (CP.inclusion 3 (Three.bottom z))) ∙ cong (power 2)
          (r (CP.inclusion 3 (Three.bottom z)) ∙ cong (power 15)
            (q (Three.bottom z) ∙ cong (power 2) (p z))) }) (extend 5 2 twelve h) })
        (extend 4 15 ten g) }) (extend 3 2 eight f) }) Three.build

scale-by : ℕ → GroupHom G G
scale-by n = Torsion.scale G (π'-comm 12 {A = S₊∙ 3}) n

module At (n : ℕ) where
  multiple = compGroupHom (scale-by 24) (scale-by n)

  read : (CP.HP 6 → L) → fst G
  read f = fst multiple (obs 6 f)

  abstract
    detects : ¬ n mod 7 ≡ 0 → (v : Result) → ¬ (read (fst v) ≡ H.1g)
    detects nz (f , p) eq = T.rec isProp⊥ (λ { (g , q) →
      Cup.no-extension (power n ∘ power 24 ∘ line)
        (Cup.raise n nz (power 24 ∘ line) (Cup.raise 24 snotz line good)) g
        (λ x → q (bottom x) ∙ cong (power n ∘ power 24) (p x)) })
      (extend' 6 n (power 24 ∘ f) (cong (fst (scale-by n)) (scale 6 24 f) ∙ eq))

  module Compare
    (p₅ : Exponent 2 (π'Gr 4 (S₊∙ 3)))
    (p₇ : Exponent 2 (π'Gr 6 (S₊∙ 3)))
    (p₉ : Exponent 3 (π'Gr 8 (S₊∙ 3)))
    (p₁₁ : Exponent 2 (π'Gr 10 (S₊∙ 3)))
    (p₁₃ : Exponent n (π'Gr 12 (S₊∙ 3))) where

    private
      module Diff (d : CP.HP 6 → L) (h : (z : CP.HP 1) → d (bottom z) ≡ refl) where
        d₅ = d ∘ CP.inclusion 5
        d₄ = d₅ ∘ CP.inclusion 4
        d₃ = d₄ ∘ CP.inclusion 3
        d₂ = d₃ ∘ CP.inclusion 2

        abstract
          a : T.∥ ((z : CP.HP 3) → power 4 (d₃ z) ≡ refl) ∥₁
          a = T.rec T.squash₁ (λ r → T.map (λ p z → sym (power-times 2 2 (d₃ z)) ∙ p z)
            (step 2 2 p₇ (power 2 ∘ d₃) r)) (step 1 2 p₅ d₂ h)

          b : T.∥ ((z : CP.HP 4) → power 12 (d₄ z) ≡ refl) ∥₁
          b = T.rec T.squash₁ (λ r → T.map (λ p z → sym (power-times 3 4 (d₄ z)) ∙ p z)
            (step 3 3 p₉ (power 4 ∘ d₄) r)) a

          c : T.∥ ((z : CP.HP 5) → power 24 (d₅ z) ≡ refl) ∥₁
          c = T.rec T.squash₁ (λ r → T.map (λ p z → sym (power-times 2 12 (d₅ z)) ∙ p z)
            (step 4 2 p₁₁ (power 12 ∘ d₅) r)) b

          annihilate : read d ≡ H.1g
          annihilate = sym (cong (fst (scale-by n)) (scale 6 24 d))
            ∙ sym (scale 6 n (power 24 ∘ d))
            ∙ T.rec (H.is-set _ _) (λ r → T.rec (H.is-set _ _)
              (λ p → cong (obs 6) (funExt p) ∙ zero 6)
              (step 5 n p₁₃ (power 24 ∘ d) r)) c

    abstract
      agree : (f g : CP.HP 6 → L) → ((z : CP.HP 1) → f (bottom z) ≡ g (bottom z)) →
        read f ≡ read g
      agree f g on-line =
        cong (fst multiple) (cong (obs 6) (funExt split) ∙ add 6 d g)
        ∙ pres· (snd multiple) (obs 6 d) (obs 6 g)
        ∙ cong (H._· read g) (Diff.annihilate d null) ∙ H.·IdL _
        where
        d : CP.HP 6 → L
        d x = f x ∙ sym (g x)
        split : (x : CP.HP 6) → f x ≡ d x ∙ g x
        split x = rUnit (f x) ∙ cong (f x ∙_) (sym (lCancel (g x))) ∙ assoc (f x) (sym (g x)) (g x)
        null : (z : CP.HP 1) → d (bottom z) ≡ refl
        null z = cong (_∙ sym (g (bottom z))) (on-line z) ∙ rCancel (g (bottom z))
