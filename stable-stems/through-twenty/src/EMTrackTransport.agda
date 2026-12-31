{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackTransport where

-- Change the direction of a measured track or carry it to another
-- domain. A restriction uses the character pulled back on cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import EMTrackTest using (module At; module F)
open import AdamsTerms using (H)
open IsGroupHom
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

open import Cubical.Data.Bool using (true)
import EMTrackMark as Marks
private
  cancel : (i j : Bool) → false ≡ i F.+ j → i ≡ j
  cancel false false _ = refl
  cancel true true _ = refl
  cancel false true e = e
  cancel true false e = sym e

module On (k : ℕ) (X : Pointed₀) where
  module A = Marks.Over k X
  module D = A.D
  open D using (n; B)
  open D.On X using (Track; difference)
  open A using (U)
  private
    abstract
      reverse-δ : {x y : B} (p q : x ≡ y) → D.δ (sym p) (sym q) ≡ D.δ q p
      reverse-δ p q = sym (D.suffix (sym p) (sym q) q)
        ∙ cong (D.δ (sym p ∙ q)) (lCancel q ∙ sym (lCancel p))
        ∙ D.prefix (sym p) q p
  module Along (ψ : AbGroupHom (H X n) Scalars) where
    module M = A.AtTest ψ
    open At.On k X ψ using (read; compose; zero-bit)
    abstract
      reverse : {a b : U} → M.Mark a b → M.Mark b a
      reverse {a} {b} m = M.Pair.project b a m (λ p x → sym (p x))
        λ p q → cong (fst ψ) (cong (D.class X) (funExt λ x → reverse-δ (p x) (q x)))
          ∙ cancel (read q p) (read p q) (sym (zero-bit q) ∙ compose q p q)

      apply : {Y : Pointed₀} (f : X →∙ Y) {a b : typ Y → B} →
        Marks.Over.AtTest.Mark k Y (compGroupHom (coHomHom∙ n f) ψ) a b →
        M.Mark (λ x → a (fst f x)) (λ x → b (fst f x))
      apply f {a} {b} m = M.Pair.project (λ x → a (fst f x)) (λ x → b (fst f x))
        m (λ p x → p (fst f x)) (λ p q → cong (fst ψ) (D.natural f (λ y → D.δ (p y) (q y))))
