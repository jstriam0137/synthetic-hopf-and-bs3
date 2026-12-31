{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackTest where

-- Measuring homotopies by a character on lower cohomology. If the
-- test annihilates the image of the middle space, a mere homotopy
-- there is sufficient to compare two specified tracks in the source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM; ΩEM+1→EM-gen; ΩEM+1-gen→EM-0ₖ; Iso-EM-ΩEM+1)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-loop-standard)
open import SuspendedProjectiveClass using (K)
import EMTrackClass
open IsGroupHom
module F = AbGroupStr (snd Scalars)

module At (k : ℕ) where
  module D = EMTrackClass.At ℤ/2 k
  open D using (n; A; B)
  private
    abstract
      loop : {x : B} (p : x ≡ pt (K (suc n))) (v : A) → D.δ p (p ∙ cup-loop n v) ≡ v
      loop p v = cong (ΩEM+1→EM-gen n (pt (K (suc n))))
        (assoc (sym p) p (cup-loop n v) ∙ cong (_∙ cup-loop n v) (lCancel p)
          ∙ sym (lUnit (cup-loop n v)))
        ∙ ΩEM+1-gen→EM-0ₖ n (cup-loop n v)
        ∙ cong (ΩEM+1→EM n) (λ i → fst (cup-loop-standard n i) v)
        ∙ Iso.ret (Iso-EM-ΩEM+1 n) v

  module On (W : Pointed₀) (ψ : AbGroupHom (D.H W) Scalars) where
    open D.On W
    read : {a b : typ W → B} → Track a b → Track a b → Bool
    read p q = fst ψ (difference p q)

    abstract
      zero-bit : {a b : typ W → B} (p : Track a b) → read p p ≡ false
      zero-bit p = cong (fst ψ) (zero p) ∙ pres1 (snd ψ)
      compose : {a b : typ W → B} (p q r : Track a b) → read p r ≡ read p q F.+ read q r
      compose p q r = cong (fst ψ) (sum p q r) ∙ pres· (snd ψ) (difference p q) (difference q r)
      along : {a : typ W → B} (p : Track a (λ _ → pt (K (suc n)))) (v : W →∙ K n) →
        read p (λ x → p x ∙ cup-loop n (fst v x)) ≡ fst ψ ∣ v ∣₂
      along p v = cong (fst ψ) (cong (D.class W) (funExt λ x → loop (p x) (fst v x))
        ∙ D.pointed W v)

    module Through {M : Pointed₀} (u : W →∙ M)
        (annihilates : (z : fst (D.H M)) → fst ψ (coHomFun∙ n u z) ≡ false)
        {f g : typ M → B} (exists : T.∥ D.On.Track M f g ∥₁)
        {a b : typ W → B} (start : Track a (λ x → f (fst u x)))
        (end : Track (λ x → g (fst u x)) b) where
      route : D.On.Track M f g → Track a b
      route h x = start x ∙ h (fst u x) ∙ end x

      abstract
        immaterial : (h h′ : D.On.Track M f g) → read (route h) (route h′) ≡ false
        immaterial h h′ = cong (fst ψ)
          (before start (λ x → h (fst u x) ∙ end x) (λ x → h′ (fst u x) ∙ end x)
            ∙ after (λ x → h (fst u x)) (λ x → h′ (fst u x)) end
            ∙ D.natural u (λ x → D.δ (h x) (h′ x)))
          ∙ annihilates (D.On.difference M h h′)

        independent : (p : Track a b) (h h′ : D.On.Track M f g) → read p (route h) ≡ read p (route h′)
        independent p h h′ = compose p (route h′) (route h)
          ∙ cong (read p (route h′) F.+_) (immaterial h′ h) ∙ F.+IdR _

      bit : Track a b → Bool
      bit p = T.rec→Set F.is-set (λ h → read p (route h)) (independent p) exists

      abstract
        computes : (p : Track a b) (h : D.On.Track M f g) → bit p ≡ read p (route h)
        computes p h = cong (T.rec→Set F.is-set (λ h → read p (route h)) (independent p))
          (T.squash₁ exists T.∣ h ∣₁)

        changes : (p q : Track a b) → bit p ≡ read p q F.+ bit q
        changes p q = T.rec (F.is-set _ _) (λ h → computes p h ∙ compose p q (route h)
          ∙ cong (read p q F.+_) (sym (computes q h))) exists
