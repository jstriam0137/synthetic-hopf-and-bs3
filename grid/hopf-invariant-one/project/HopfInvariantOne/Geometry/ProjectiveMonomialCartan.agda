{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveMonomialCartan where

-- Cartan expansion with an arbitrary positive number of projective
-- factors. The readout may be any actual additive cohomology
-- coordinate in each degree, including the projective Künneth duals.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; _∸_)
open import Cubical.Data.Bool using (Bool; false; true; _and_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom; 0ₕ)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Algebra.ProjectiveCartanExpressions as E
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F

data Monomial (L : Type₀) : Type₀ where
  single : L → ℕ → Monomial L
  append : Monomial L → L → ℕ → Monomial L

degree : ∀ {L} → Monomial L → ℕ
degree (single l a) = a
degree (append m l a) = degree m + a

step : ∀ {L} → ℕ → Monomial L → (Monomial L → Bool) → Bool
step i (single l a) f = choose₂ a i and f (single l (a + i))
step i (append m l a) f = F.total i λ j → choose₂ a j and step (i ∸ j) m (λ m′ → f (append m′ l (a + j)))

expand : ∀ {L} → List ℕ → (Monomial L → Bool) → Monomial L → Bool
expand [] f = f
expand (i ∷ is) f m = step i m (expand is f)

module At (X L : Type₀) (axis : L → X → RP.X) where
  module Q = F.At X using (module C; Coordinates; cartan; square; append; zero-right)
  module P = E.At X L axis using (realize; actual)
  leaf : (l : L) (a : ℕ) → Bool → Q.C.H a
  leaf l a b = P.realize (E.power l a b)
  realize : (m : Monomial L) → Q.C.H (degree m)
  realize (single l a) = leaf l a true
  realize (append m l a) = Q.C.cupH⁺ (degree m) a (realize m) (leaf l a true)
  read : Q.Coordinates → Monomial L → Bool
  read ρ m = ρ (degree m) .fst (realize m)
  private
    gone : ∀ l a → leaf l a false ≡ 0ₕ a
    gone l a = IsGroupHom.pres1 (coHomHom {G = ℤ/2} a (axis l) .snd)
    gated : ∀ ρ l a b → ρ a .fst (leaf l a b) ≡ b and read ρ (single l a)
    gated ρ l a true = refl
    gated ρ l a false = cong (ρ a .fst) (gone l a) ∙ IsGroupHom.pres1 (ρ a .snd)

  one-square : ∀ (ρ : Q.Coordinates) i m → read (Q.square ρ i) m ≡ step i m (read ρ)
  one-square ρ i (single l a) = cong (ρ (a + i) .fst) (P.actual i (E.power l a true)) ∙ gated ρ l (a + i) (choose₂ a i)
  one-square ρ i (append m l a) = Q.cartan ρ (degree m) a i (realize m) (leaf l a true) ∙ F.congruent i _ _
    (λ j _ → choose j (choose₂ a j) (P.actual j (E.power l a true)))
    where
    choose : ∀ j b → Q.C.SqH⁺ a j (leaf l a true) ≡ leaf l (a + j) b →
      Q.append ρ (a + j) (Q.C.SqH⁺ a j (leaf l a true)) (degree m + (i ∸ j)) .fst (Q.C.SqH⁺ (degree m) (i ∸ j) (realize m))
      ≡ b and step (i ∸ j) m (λ m′ → read ρ (append m′ l (a + j)))
    choose j false e = cong (ρ _ .fst) (cong (Q.C.cupH⁺ _ _ _) (e ∙ gone l (a + j)) ∙ Q.zero-right _ _ _) ∙ IsGroupHom.pres1 (ρ _ .snd)
    choose j true e = cong (λ v → Q.append ρ (a + j) v _ .fst (Q.C.SqH⁺ (degree m) (i ∸ j) (realize m))) e
      ∙ one-square (Q.append ρ (a + j) (leaf l (a + j) true)) (i ∸ j) m

  word-read : Q.Coordinates → List ℕ → Q.Coordinates
  word-read ρ [] = ρ
  word-read ρ (i ∷ is) = Q.square (word-read ρ is) i
  word : (ρ : Q.Coordinates) (is : List ℕ) (m : Monomial L) → read (word-read ρ is) m ≡ expand is (read ρ) m
  word ρ [] m = refl
  word ρ (i ∷ is) m = one-square (word-read ρ is) i m ∙ cong (step i m) (funExt (word ρ is))
