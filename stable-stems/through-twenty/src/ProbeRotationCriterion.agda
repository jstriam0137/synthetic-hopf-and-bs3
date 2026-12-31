{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationCriterion where

-- The low equations and the rotation identity leave four readings
-- out of nine. Vanishing of those four kills every primary class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import SuspendedProjectiveClass using (K)
open import ProbeComparisonProduct using (_∧c_; module Split)

private module ProbeRotationBasis where
  -- The three factors of the middle rotation space, in degree 59.
  open import Cubical.Data.Bool using (false)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import AdamsTerms using (H)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open IsGroupHom
  open import ProbeRotationColumns using (M; entry)
  open import ProbeCharacter using (χ; map; module B)
  open import ProbeComparisonBasis using (module Named; module Six)
  open import SingleEMBasis using (module Window)

  module Seven where
    open Named 51 7 public
    abstract
      w421 : point (4 ∷ 2 ∷ 1 ∷ []) ≡ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 u)))
      w421 = reads (4 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 u))) (A.R.word-agrees 52 (4 ∷ 2 ∷ 1 ∷ []) u)
      w52 : point (5 ∷ 2 ∷ []) ≡ (SqRed⁺ 54 5 (SqRed⁺ 52 2 u))
      w52 = reads (5 ∷ 2 ∷ []) (SqRed⁺ 54 5 (SqRed⁺ 52 2 u)) (A.R.word-agrees 52 (5 ∷ 2 ∷ []) u)
      w61 : point (6 ∷ 1 ∷ []) ≡ (SqRed⁺ 53 6 (SqRed⁺ 52 1 u))
      w61 = reads (6 ∷ 1 ∷ []) (SqRed⁺ 53 6 (SqRed⁺ 52 1 u)) (A.R.word-agrees 52 (6 ∷ 1 ∷ []) u)
      w7 : point (7 ∷ []) ≡ (SqRed⁺ 52 7 u)
      w7 = reads (7 ∷ []) (SqRed⁺ 52 7 u) (A.R.word-agrees 52 (7 ∷ []) u)

  module Five where
    open Named 53 5 public
    abstract
      w41 : point (4 ∷ 1 ∷ []) ≡ (SqRed⁺ 55 4 (SqRed⁺ 54 1 u))
      w41 = reads (4 ∷ 1 ∷ []) (SqRed⁺ 55 4 (SqRed⁺ 54 1 u)) (A.R.word-agrees 54 (4 ∷ 1 ∷ []) u)
      w5 : point (5 ∷ []) ≡ (SqRed⁺ 54 5 u)
      w5 = reads (5 ∷ []) (SqRed⁺ 54 5 u) (A.R.word-agrees 54 (5 ∷ []) u)

  private
    module A = Split 59 (21 , refl) {K 52} {Product∙ (K 53) (K 54)}
      (isConnectedSubtr 42 11 (isConnectedEM 52))
      (isConnectedSubtr 42 12 (isConnectedEM 53) ∧c isConnectedSubtr 42 13 (isConnectedEM 54))
      using (combine; l; q; r)
    module D = Split 59 (21 , refl) {K 53} {K 54}
      (isConnectedSubtr 42 12 (isConnectedEM 53)) (isConnectedSubtr 42 13 (isConnectedEM 54))
      using (D; combine; l; p; q; r)
    module F = Exact.Functor ℤ/2 59 using (compose; homotopy)

  module Test {W : Pointed₀} (f : W →∙ M) (ψ : χ W) where
    private
      τ = map f ψ
      p2 = entry 2 ∘∙ f
      h2 = map p2 ψ
      p3 = entry 3 ∘∙ f
      h3 = map p3 ψ
      p4 = entry 4 ∘∙ f
      h4 = map p4 ψ

    module Given
      (h421 : fst ψ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 ∣ p2 ∣₂))) ≡ false)
      (h52 : fst ψ (SqRed⁺ 54 5 (SqRed⁺ 52 2 ∣ p2 ∣₂)) ≡ false)
      (h61 : fst ψ (SqRed⁺ 53 6 (SqRed⁺ 52 1 ∣ p2 ∣₂)) ≡ false)
      (h7 : fst ψ (SqRed⁺ 52 7 ∣ p2 ∣₂) ≡ false)
      (h42 : fst ψ (SqRed⁺ 55 4 (SqRed⁺ 53 2 ∣ p3 ∣₂)) ≡ false)
      (h51 : fst ψ (SqRed⁺ 54 5 (SqRed⁺ 53 1 ∣ p3 ∣₂)) ≡ false)
      (h6 : fst ψ (SqRed⁺ 53 6 ∣ p3 ∣₂) ≡ false)
      (h41 : fst ψ (SqRed⁺ 55 4 (SqRed⁺ 54 1 ∣ p4 ∣₂)) ≡ false)
      (h5 : fst ψ (SqRed⁺ 54 5 ∣ p4 ∣₂) ≡ false)
      where
      private
        abstract
          r421 : fst h2 (Seven.point (4 ∷ 2 ∷ 1 ∷ [])) ≡ false
          r421 = cong (fst h2) Seven.w421 ∙ cong (fst ψ)
            (SqRed⁺-natural 55 4 p2 (SqRed⁺ 53 2 (SqRed⁺ 52 1 Seven.u)) ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 53 2 p2 (SqRed⁺ 52 1 Seven.u) ∙ cong (SqRed⁺ 53 2) (SqRed⁺-natural 52 1 p2 Seven.u))
              ∙ cong (λ z → (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z)))) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 52) refl)))
            ∙ h421
          r52 : fst h2 (Seven.point (5 ∷ 2 ∷ [])) ≡ false
          r52 = cong (fst h2) Seven.w52 ∙ cong (fst ψ)
            (SqRed⁺-natural 54 5 p2 (SqRed⁺ 52 2 Seven.u) ∙ cong (SqRed⁺ 54 5) (SqRed⁺-natural 52 2 p2 Seven.u)
              ∙ cong (λ z → (SqRed⁺ 54 5 (SqRed⁺ 52 2 z))) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 52) refl)))
            ∙ h52
          r61 : fst h2 (Seven.point (6 ∷ 1 ∷ [])) ≡ false
          r61 = cong (fst h2) Seven.w61 ∙ cong (fst ψ)
            (SqRed⁺-natural 53 6 p2 (SqRed⁺ 52 1 Seven.u) ∙ cong (SqRed⁺ 53 6) (SqRed⁺-natural 52 1 p2 Seven.u)
              ∙ cong (λ z → (SqRed⁺ 53 6 (SqRed⁺ 52 1 z))) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 52) refl)))
            ∙ h61
          r7 : fst h2 (Seven.point (7 ∷ [])) ≡ false
          r7 = cong (fst h2) Seven.w7 ∙ cong (fst ψ)
            (SqRed⁺-natural 52 7 p2 Seven.u
              ∙ cong (λ z → (SqRed⁺ 52 7 z)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 52) refl)))
            ∙ h7
          zero2 : (z : fst (H (K 52) 59)) → fst τ (coHomFun∙ 59 (entry 2) z) ≡ false
          zero2 z = cong (fst ψ) (F.compose f (entry 2) z)
            ∙ Seven.zero-on (Window.generate 51 7 (44 , refl)) h2
                (r421 , r52 , r61 , r7 , tt) z
          r42 : fst h3 (Six.point (4 ∷ 2 ∷ [])) ≡ false
          r42 = cong (fst h3) Six.w42 ∙ cong (fst ψ)
            (SqRed⁺-natural 55 4 p3 (SqRed⁺ 53 2 Six.u) ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 53 2 p3 Six.u)
              ∙ cong (λ z → (SqRed⁺ 55 4 (SqRed⁺ 53 2 z))) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 53) refl)))
            ∙ h42
          r51 : fst h3 (Six.point (5 ∷ 1 ∷ [])) ≡ false
          r51 = cong (fst h3) Six.w51 ∙ cong (fst ψ)
            (SqRed⁺-natural 54 5 p3 (SqRed⁺ 53 1 Six.u) ∙ cong (SqRed⁺ 54 5) (SqRed⁺-natural 53 1 p3 Six.u)
              ∙ cong (λ z → (SqRed⁺ 54 5 (SqRed⁺ 53 1 z))) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 53) refl)))
            ∙ h51
          r6 : fst h3 (Six.point (6 ∷ [])) ≡ false
          r6 = cong (fst h3) Six.w6 ∙ cong (fst ψ)
            (SqRed⁺-natural 53 6 p3 Six.u
              ∙ cong (λ z → (SqRed⁺ 53 6 z)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 53) refl)))
            ∙ h6
          zero3 : (z : fst (H (K 53) 59)) → fst τ (coHomFun∙ 59 (entry 3) z) ≡ false
          zero3 z = cong (fst ψ) (F.compose f (entry 3) z)
            ∙ Six.zero-on (Window.generate 52 6 (46 , refl)) h3
                (r42 , r51 , r6 , tt) z
          r41 : fst h4 (Five.point (4 ∷ 1 ∷ [])) ≡ false
          r41 = cong (fst h4) Five.w41 ∙ cong (fst ψ)
            (SqRed⁺-natural 55 4 p4 (SqRed⁺ 54 1 Five.u) ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 54 1 p4 Five.u)
              ∙ cong (λ z → (SqRed⁺ 55 4 (SqRed⁺ 54 1 z))) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 54) refl)))
            ∙ h41
          r5 : fst h4 (Five.point (5 ∷ [])) ≡ false
          r5 = cong (fst h4) Five.w5 ∙ cong (fst ψ)
            (SqRed⁺-natural 54 5 p4 Five.u
              ∙ cong (λ z → (SqRed⁺ 54 5 z)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 54) refl)))
            ∙ h5
          zero4 : (z : fst (H (K 54) 59)) → fst τ (coHomFun∙ 59 (entry 4) z) ≡ false
          zero4 z = cong (fst ψ) (F.compose f (entry 4) z)
            ∙ Five.zero-on (Window.generate 53 5 (48 , refl)) h4
                (r41 , r5 , tt) z

      abstract
        vanishes : (z : fst (H M 59)) → fst τ z ≡ false
        vanishes z = cong (fst τ) (A.combine z) ∙ pres· (snd τ) _ _
          ∙ cong₂ B._+_ (zero2 (coHomFun∙ 59 A.l z)) (middle (coHomFun∙ 59 A.r z))
          where
          middle : (q : fst (H D.D 59)) → fst τ (coHomFun∙ 59 A.q q) ≡ false
          middle q = cong (fst (map A.q τ)) (D.combine q) ∙ pres· (snd (map A.q τ)) _ _
            ∙ cong₂ B._+_ (cong (fst τ) (F.compose A.q D.p (coHomFun∙ 59 D.l q) ∙ F.homotopy (D.p ∘∙ A.q) (entry 3) (λ _ → refl) (coHomFun∙ 59 D.l q))
              ∙ zero3 (coHomFun∙ 59 D.l q))
              (cong (fst τ) (F.compose A.q D.q (coHomFun∙ 59 D.r q) ∙ F.homotopy (D.q ∘∙ A.q) (entry 4) (λ _ → refl) (coHomFun∙ 59 D.r q)) ∙ zero4 (coHomFun∙ 59 D.r q))

open import Cubical.Data.Bool using (false)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H)
open import Cubical.Algebra.AbGroup.Base
open IsGroupHom
open import ProbeRotationColumns using (M; entry)
open import ProbeCharacter using (χ; module B)

module Over (W : Pointed₀) (ψ : χ W)
    (kills : (x : fst (H W 52)) (y : fst (H W 53)) →
      fst ψ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
        (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x)) ≡ false) where
  private
    module A = AbGroupStr (snd (H W 59))
    abstract
      fifth : (z : fst (H W 53)) → fst ψ (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) ≡ false
      fifth z = cong (fst ψ) (sym eq) ∙ kills (0ₕ∙ 52) z
        where
        eq : SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 (0ₕ∙ 52))) A.+
          (SqRed⁺ 54 5 (SqRed⁺ 53 1 z) A.+ SqRed⁺ 52 7 (0ₕ∙ 52)) ≡ SqRed⁺ 54 5 (SqRed⁺ 53 1 z)
        eq = cong₂ A._+_
          (cong (SqRed⁺ 55 4) (cong (SqRed⁺ 53 2) (pres1 (snd (SqRed⁺Hom 52 1)))
            ∙ pres1 (snd (SqRed⁺Hom 53 2))) ∙ pres1 (snd (SqRed⁺Hom 55 4)))
          (cong (SqRed⁺ 54 5 (SqRed⁺ 53 1 z) A.+_) (pres1 (snd (SqRed⁺Hom 52 7)))
            ∙ A.+IdR _) ∙ A.+IdL _

  abstract
    annihilates : (z : fst (H W 53)) → fst ψ (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) ≡ false
    annihilates = fifth

  module On (u : W →∙ M)
    (a : SqRed⁺ 52 1 (coHomFun∙ 52 u ∣ entry 2 ∣₂) ≡ 0ₕ∙ 53)
    (b : SqRed⁺ 53 2 (coHomFun∙ 53 u ∣ entry 3 ∣₂) ≡ 0ₕ∙ 55) where
    x = coHomFun∙ {G = ℤ/2} 52 u ∣ entry 2 ∣₂
    y = coHomFun∙ {G = ℤ/2} 53 u ∣ entry 3 ∣₂
    z = coHomFun∙ {G = ℤ/2} 54 u ∣ entry 4 ∣₂
    private
      abstract
        first : SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) ≡ A.0g
        first = cong (SqRed⁺ 55 4) (cong (SqRed⁺ 53 2) a ∙ pres1 (snd (SqRed⁺Hom 53 2)))
          ∙ pres1 (snd (SqRed⁺Hom 55 4))

        seven : fst ψ (SqRed⁺ 52 7 x) ≡ false
        seven = cong (fst ψ) (sym (cong₂ A._+_ first
          (cong (A._+ SqRed⁺ 52 7 x)
            (cong (SqRed⁺ 54 5) (pres1 (snd (SqRed⁺Hom 53 1))) ∙ pres1 (snd (SqRed⁺Hom 54 5)))
            ∙ A.+IdL _) ∙ A.+IdL _)) ∙ kills x (0ₕ∙ 53)

        six : fst ψ (SqRed⁺ 53 6 (SqRed⁺ 52 1 x)) ≡ false
        six = cong (fst ψ) (cong (SqRed⁺ 53 6) a ∙ pres1 (snd (SqRed⁺Hom 53 6))) ∙ pres1 (snd ψ)
        four : fst ψ (SqRed⁺ 55 4 (SqRed⁺ 53 2 y)) ≡ false
        four = cong (fst ψ) (cong (SqRed⁺ 55 4) b ∙ pres1 (snd (SqRed⁺Hom 55 4))) ∙ pres1 (snd ψ)

    abstract
      criterion : fst ψ (SqRed⁺ 54 5 (SqRed⁺ 52 2 x)) ≡ false →
        fst ψ (SqRed⁺ 53 6 y) ≡ false →
        fst ψ (SqRed⁺ 55 4 (SqRed⁺ 54 1 z)) ≡ false → fst ψ (SqRed⁺ 54 5 z) ≡ false →
        (w : fst (H M 59)) → fst ψ (coHomFun∙ 59 u w) ≡ false
      criterion x₀ y₀ z₀ z₁ = ProbeRotationBasis.Test.Given.vanishes u ψ
        (cong (fst ψ) first ∙ pres1 (snd ψ)) x₀ six seven four (fifth y) y₀ z₀ z₁
