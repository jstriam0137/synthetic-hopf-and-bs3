{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveThreeFactorCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool; false; true; _and_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ; coHomHom)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
import HopfInvariantOne.Algebra.ProjectiveCartanExpressions as E
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
open import HopfInvariantOne.Geometry.Degree32ProjectiveProductExpansion using (Axis; x; y; z; Product; label; monomial; degree)
open import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable using (Exponents)

module Q = F.At Product using (module C; Coordinates; cartan; append; square; zero-left; zero-right)
module P = E.At Product Axis label using (realize; actual)
evaluation : Q.Coordinates → Exponents → Bool
evaluation ρ e = ρ (degree e) .fst (P.realize (monomial e))

private
  triple : ∀ a b c → Bool → Bool → Bool → E.Expr Axis ((c + b) + a)
  triple a b c A B C = E.cup (E.cup (E.power z c C) (E.power y b B)) (E.power x a A)
  gone : ∀ l n → P.realize (E.power l n false) ≡ 0ₕ n
  gone l n = IsGroupHom.pres1 (coHomHom {G = ℤ/2} n (label l) .snd)
  gates : ∀ ρ a b c A B C → ρ ((c + b) + a) .fst (P.realize (triple a b c A B C))
    ≡ A and ((B and C) and evaluation ρ (a , b , c))
  gates ρ a b c false B C = cong (ρ _ .fst) (cong (Q.C.cupH⁺ (c + b) a _) (gone x a)
    ∙ Q.zero-right _ _ _) ∙ IsGroupHom.pres1 (ρ _ .snd)
  gates ρ a b c true false C = cong (ρ _ .fst) (cong (λ h → Q.C.cupH⁺ (c + b) a h (P.realize (E.power x a true)))
    (cong (Q.C.cupH⁺ c b _) (gone y b) ∙ Q.zero-right c b _) ∙ Q.zero-left (c + b) a _)
    ∙ IsGroupHom.pres1 (ρ _ .snd)
  gates ρ a b c true true false = cong (ρ _ .fst) (cong (λ h → Q.C.cupH⁺ (c + b) a h (P.realize (E.power x a true)))
    (cong (λ h → Q.C.cupH⁺ c b h (P.realize (E.power y b true))) (gone z c) ∙ Q.zero-left c b _) ∙ Q.zero-left (c + b) a _)
    ∙ IsGroupHom.pres1 (ρ _ .snd)
  gates ρ a b c true true true = refl

open import HopfInvariantOne.Algebra.ThreeFactorPolynomialStep public using (one-step; expand)

step : ∀ ρ i e → evaluation (Q.square ρ i) e ≡ one-step i (evaluation ρ) e
step ρ i (a , b , c) = Q.cartan ρ (c + b) a i (Q.C.cupH⁺ c b Z Y) X
  ∙ F.congruent i _ _ (λ j _ → Q.cartan (Q.append ρ (a + j) (Q.C.SqH⁺ a j X)) c b (i ∸ j) Z Y
    ∙ F.congruent (i ∸ j) _ _ (λ k _ → term j k))
  where
  X = P.realize (E.power x a true)
  Y = P.realize (E.power y b true)
  Z = P.realize (E.power z c true)
  term : ∀ j k → let l = (i ∸ j) ∸ k in
    Q.append (Q.append ρ (a + j) (Q.C.SqH⁺ a j X)) (b + k) (Q.C.SqH⁺ b k Y)
      (c + l) .fst (Q.C.SqH⁺ c l Z)
    ≡ choose₂ a j and ((choose₂ b k and choose₂ c l) and evaluation ρ (a + j , b + k , c + l))
  term j k = cong (ρ _ .fst) (cong₂ (Q.C.cupH⁺ _ _)
    (cong₂ (Q.C.cupH⁺ _ _) (P.actual l (E.power z c true)) (P.actual k (E.power y b true)))
    (P.actual j (E.power x a true))) ∙ gates ρ (a + j) (b + k) (c + l) _ _ _
    where l = (i ∸ j) ∸ k

read-word : Q.Coordinates → List ℕ → Q.Coordinates
read-word ρ [] = ρ
read-word ρ (i ∷ is) = Q.square (read-word ρ is) i
word : ∀ ρ is e → evaluation (read-word ρ is) e ≡ expand is (evaluation ρ) e
word ρ [] e = refl
word ρ (i ∷ is) e = step (read-word ρ is) i e ∙ cong (λ f → one-step i f e) (funExt (word ρ is))
