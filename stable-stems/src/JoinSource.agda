{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module JoinSource where

-- Precomposing on the right join factor by the torus boundary
-- gives the degree-two component of the Whitehead square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Int.Base using (abs; ℤ)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Join using (join; join→; Iso→joinIso; inl; inr; push)
import Cubical.HITs.SetTruncation as ST
open import JoinDegree using (degree; pointed; right)
open import JoinFourDegree using (U₂; chart₂)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_; _→∙_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.Nat as Nat
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import TorusSmallRestriction as S
import TorusCross
import BS3Diagonal as Base
import CayleyDicksonTorusRestriction as R

private
  abstract
    step : {x y : ℤ} → x ≡ y → abs y ≡ 2 → abs x ≡ 2
    step p h = cong abs p ∙ h

    component-degree : (n : ℕ) (u : GroupEquiv (π'Gr n (S₊∙ (suc n))) ℤGroup)
      (p : u ≡ GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))
      (f : S₊∙ (suc n) →∙ S₊∙ (suc n)) →
      abs (u .fst .fst ST.∣ f ∣₂) ≡ 2 →
      abs (degree (suc n) (fst f)) ≡ 2
    component-degree n u p f = step (pointed n f ∙ (λ i →
      p (~ i) .fst .fst ST.∣ f ∣₂))

    test : (n : ℕ) (u : join (S₊ 3) (S₊ (suc n)) ≃ S₊ (suc (4 Nat.+ n)))
      (f : S₊∙ (suc n) →∙ S₊∙ (suc n))
      (g : S₊ (suc (4 Nat.+ n)) → S₊ (suc (4 Nat.+ n))) →
      ((x : S₊ (suc (4 Nat.+ n))) → g x ≡ fst u (join→ (idfun _) (fst f) (invEq u x))) →
      abs (degree (suc n) (fst f)) ≡ 2 →
      abs (degree (suc (4 Nat.+ n)) g) ≡ 2
    test n u f g p h = step (cong (degree (suc (4 Nat.+ n))) (funExt p)
      ∙ right 3 n (idEquiv _) (idEquiv _) u (fst f)) h

module On {ℓ : Level} (B : Pointed ℓ) (i : TorusCross.T → typ B)
  (restriction : (x : TorusCross.T) → S.bundle x ≃ (i x ≡ pt B))
  (loops : Ω B ≃∙ S₊∙ 3) where
  module D = TorusCross.On B i restriction loops
  A = join (S₊ 3) (join (S₊ 1) (TorusCross.Line TorusCross.o))

  r : S₊ 7 → A
  r = join→ (idfun _) (D.boundary ∘ sphere→Join 1 1) ∘ invEq chart₂

  private
    left : D.HS TorusCross.o ≃ U₂
    left = isoToEquiv (Iso→joinIso (equivToIso (idEquiv _))
      (equivToIso (fst D.chart)))

  e : D.HS TorusCross.o ≃ S₊ 7
  e = compEquiv left chart₂

  private
    wire : (x : U₂) →
      fst left (D.source TorusCross.o (join→ (idfun _) (D.boundary ∘ sphere→Join 1 1) x))
        ≡ join→ (idfun _) (fst D.component) x
    wire (inl x) = refl
    wire (inr x) = refl
    wire (push x y i) = refl

  abstract
    two : abs (degree 7 (fst e ∘ D.source TorusCross.o ∘ r)) ≡ 2
    two = test 2 chart₂ D.component (fst e ∘ D.source TorusCross.o ∘ r)
      (λ x → cong (fst chart₂) (wire (invEq chart₂ x)))
      (component-degree 2 TorusCross.degree TorusCross.degree-law D.component D.absolute-degree)

open On Base.B.BS3∙ (fst Base.B.Torus.maximal-torus) R.restrict Base.B.loops-sphere public
  using (A; r; e; two)
