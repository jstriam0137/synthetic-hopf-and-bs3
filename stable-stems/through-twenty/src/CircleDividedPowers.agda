{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CircleDividedPowers where

-- A single induction on the word length controls every even incidence
-- in the circle bundle over ΩS³. The derivative normalises the classes,
-- and the cup-product coefficient supplies the order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₕ; coHomGr)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.WordCoordinates using (Integral; D₁; bottom; ninth; encode)
open import StemSeven.JamesPowers using (W; Power; square; mul)
open import JamesThreeLetterProduct using (linear; quadratic)
import StemSeven.WordDerivative as D
open import EighthDividedPower using (module Next)
import CircleEighteen
open CircleEighteen.IntegralShift using (shift; from-word; next; raise-zero)
open import CircleWordOrder using (module Step)
open PlusBis

Chart : ℕ → ℕ → Type₀
Chart k m = GroupEquiv (ℤGroup/ (2 + k)) (coHomGr m R) ×
  ((x : coHom m R) → mul (2 + k) x ≡ 0ₕ m)

private
  Zero : ℕ → Type₀
  Zero n = (x : coHom n L) → x ≡ 0ₕ n

  descend : (n : ℕ) → Zero (2 +' n) → Zero n
  descend n z x = sym (Iso.sec (fst (shift n)) x)
    ∙ cong (Iso.fun (fst (shift n))) (z _) ∙ IsGroupHom.pres1 (snd (shift n))

  -- The left and right cup products use different sums of degrees.
  compare : (n k : ℕ) (a : coHom n L) → Zero (suc n) → Integral n a →
    (m : ℕ) (p : n +' 2 ≡ m) (b : coHom m L) → Integral m b →
    subst (λ j → coHom j L) p (a ⌣ D₁) ≡ mul (2 + k) b → Chart k m
  compare n k a z u _ = J (λ m p → (b : coHom m L) → Integral m b →
    subst (λ j → coHom j L) p (a ⌣ D₁) ≡ mul (2 + k) b → Chart k m) base
    where
    base : (b : coHom (n +' 2) L) → Integral (n +' 2) b →
      transport refl (a ⌣ D₁) ≡ mul (2 + k) b → Chart k (n +' 2)
    base b v eq = C.equivalence , C.annihilate
      where module C = Step n k a b z u v (sym (transportRefl _) ∙ eq)

Coordinates : ℕ → ℕ → Type₁
Coordinates l k =
  Σ[ f ∈ (W → coHomK (suc l)) ] Σ[ g ∈ (W → coHomK (3 + l)) ]
    D.On.Law (suc l) g f × Integral (suc l) (from-word (suc l) f) ×
    Zero (2 + l) × Power (suc l) (2 + k) f g

private
  pattern coordinates f g law a z p = f , g , law , a , z , p

  abstract
    raise : (l k : ℕ) → Coordinates l k → Coordinates (2 + l) (suc k)
    raise l k (coordinates f g law a z p) = coordinates g N.word (λ _ _ → refl)
      (next (suc l) g f law a) (raise-zero (2 + l) z) (N.coefficient p)
      where module N = Next l (2 + k) f g law

    order : (l k : ℕ) → Coordinates l k → Chart k (3 + l)
    order l k (coordinates f g law a z p) = compare (suc l) k (from-word (suc l) f)
      z a (3 + l) (+'-comm (suc l) 2) (from-word (3 + l) g) (next (suc l) g f law a)
      (sym (gradedComm-⌣ 2 (suc l) D₁ (from-word (suc l) f)) ∙ p (fst encode))

abstract
  column : (r : ℕ) → Coordinates (suc (r · 2)) r
  column zero = coordinates linear quadratic (λ _ _ → refl)
    bottom (descend 3 (descend 5 (descend 7 ninth))) square
  column (suc r) = raise _ _ (column r)

  chart : (r : ℕ) → Chart r (4 + r · 2)
  chart r = order _ _ (column r)
