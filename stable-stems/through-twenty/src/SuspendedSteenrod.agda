{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedSteenrod where

-- Suspension preserves the surjectivity and kernel tests of an
-- observed class. The degree-zero operation is the identity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInKer)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import AdamsTerms using (H; module At)
open import SteenrodOnClasses using (first; module AtClass)
import SteenrodShift as Shift
import SteenrodTransport as Move
import SteenrodRightOne as Words
open import BinaryLine using (module Line)
open IsGroupHom

module Bottom (d : ℕ) (X : Pointed₀) (x : fst (H X (suc d))) where
  private module A = AtClass X (suc d) x
  module L = Line (H X (suc d)) x
  private
    e = A.act 0 d
    basis : (u : BasisWord 0) → A.word 0 d u ≡ x
    basis ([] , _) = At.retract X d x
    basis ((a ∷ w) , (p , _) , r) = Empty.rec (¬-<-zero (subst (0 <_) r (<≤-trans p ≤SumLeft)))

    values : (v : fst (Words.V 0)) → L.Span (fst e v)
    values = Words.Chart.generate 0 (λ v → L.Span (fst e v)) (λ _ → T.squash₁)
      T.∣ inl (pres1 (snd e)) ∣₁
      (λ v w p q → subst L.Span (sym (pres· (snd e) v w)) (L.plus (At.red-two X (suc d)) _ _ p q))
      (λ u → T.∣ inr (A.on-basis 0 d u ∙ basis u) ∣₁)

  abstract
    spans : isSurjective e → (y : fst (H X (suc d))) → L.Span y
    spans onto y = T.rec T.squash₁ (λ v → subst L.Span (snd v) (values (fst v))) (onto y)

module Above (d : ℕ) (X : Pointed₀) (x : fst (H X (suc d))) where
  n = suc d
  S = Susp∙ (typ X)
  module U (r : ℕ) = LES.Suspension ℤ/2 (n + r)
  a = fst (LES.Suspension.up ℤ/2 n {A = X}) x
  private module A = AtClass X n x
  module B = AtClass S (suc n) a

  abstract
    raises : (r : ℕ) (v : fst (Words.V r)) →
      fst (U.up r {A = X}) (fst (A.act r (d + r)) v) ≡ fst (B.act r (n + r)) v
    raises r = Move.Raise.natural {X} {S} (n + r) (Move.suspend X (n + r)) n ≤SumLeft x
      r (d + r) refl ≤-refl

    onto : (r : ℕ) → isSurjective (A.act r (d + r)) → isSurjective (B.act r (n + r))
    onto r full y = T.map (λ v → fst v , sym (raises r (fst v))
      ∙ cong (fst (U.up r {A = X})) (snd v) ∙ U.up-down r {A = X} y)
      (full (fst (U.down r {A = X}) y))

    kernel : (r : ℕ) (v : fst (Words.V r)) → isInKer (B.act r (n + r)) v →
      isInKer (A.act r (d + r)) v
    kernel r v h = U.up-injective r {A = X} {x = fst (A.act r (d + r)) v} {y = 0ₕ∙ (n + r)}
      (raises r v ∙ h ∙ sym (pres1 (snd (U.up r {A = X}))))

    square : fst (first {X} n) x ≡ 0ₕ∙ (suc n) → fst (first {S} (suc n)) a ≡ 0ₕ∙ (2 + n)
    square z = sym (B.on-basis 1 (suc n) t)
      ∙ sym (Move.Raise.natural {X} {S} (suc n) (Move.suspend X (suc n)) n ≤-sucℕ x
          1 n (+-suc n 0 ∙ cong suc (+-zero n)) ≤-refl (Words.unit t))
      ∙ cong (fst u) (A.on-basis 1 n t ∙ z) ∙ pres1 (snd u)
      where
      t : BasisWord 1
      t = 1 ∷ [] , (≤-refl , tt , tt) , refl
      u : AbGroupHom (H X (suc n)) (H S (2 + n))
      u = LES.Suspension.up ℤ/2 (suc n) {A = X}
