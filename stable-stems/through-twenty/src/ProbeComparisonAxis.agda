{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonAxis where

-- The two variable columns of the comparison through the second layer.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import AdamsTerms using (module At)
open import SteenrodChains using (Chain; _#_; Word; shift)
open import StableProfiles using (P1; P2; R2)
open import SteenrodChains using (all; good)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import SteenrodBasisCoverage using (True)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import TwentyRelativeDomain using (add)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

trim : Chain → Chain
trim [] = []
trim ((2 # w) ∷ ts) = (2 # w) ∷ trim ts
trim ((3 # w) ∷ ts) = (3 # w) ∷ trim ts
trim (_ ∷ ts) = trim ts

T = K 47
Index = Fin 11
d : ℕ → ℕ
d i = 43 + shift P2 i

part : {W : Pointed₀} (χ : W →∙ T) (v : W →∙ K 51) (i : ℕ) → W →∙ K (d i)
part χ v 2 = Sq⁺∙ 47 1 ∘∙ χ
part χ v 3 = Sq⁺∙ 47 4 ∘∙ χ
part χ v 4 = Sq⁺∙ 51 1 ∘∙ v
part χ v 5 = add 53 (Sq⁺∙ 51 2 ∘∙ v) (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 47 2 ∘∙ χ))
part χ v 6 = add 59 (Sq⁺∙ 51 8 ∘∙ v) (Sq⁺∙ 47 12 ∘∙ χ)
part χ v 7 = Sq⁺∙ 50 10 ∘∙ (Sq⁺∙ 47 3 ∘∙ χ)
part χ v 8 = add 61 (Sq⁺∙ 53 8 ∘∙ (Sq⁺∙ 49 4 ∘∙ (Sq⁺∙ 47 2 ∘∙ χ))) (Sq⁺∙ 47 14 ∘∙ χ)
part χ v 9 = add 63 (Sq⁺∙ 55 8 ∘∙ (Sq⁺∙ 51 4 ∘∙ v)) (Sq⁺∙ 47 16 ∘∙ χ)
part χ v 10 = add 75 (Sq⁺∙ 51 24 ∘∙ v) (Sq⁺∙ 47 28 ∘∙ χ)
part χ v _ = const∙ _ _

module On (U : Pointed₀) (χ : U →∙ T) (v : U →∙ K 51) where
  entry : (i : ℕ) → U →∙ K (43 + shift P1 i)
  entry 2 = χ
  entry 3 = v
  entry _ = const∙ _ _

  module A = At U
  module G = AbGroupStr (snd A.V)
  module C = A.Classes P1 42 (λ i → ∣ entry i ∣₂)
  open C.Full using (read; term)

  private
    drop : (i : ℕ) (w : Word) (t : Chain) → ∣ entry i ∣₂ ≡ 0ₕ∙ (43 + shift P1 i) →
      read ((i # w) ∷ t) ≡ read t
    drop i w t p =
      cong (G._+ read t) (cong (A.R.Words.evaluate w)
        (cong (fst (A.R.embed (43 + shift P1 i))) p ∙ pres1 (snd (A.R.embed (43 + shift P1 i))))
        ∙ A.A.unit w) ∙ G.+IdL _

    step : (i : ℕ) (w : Word) (t : Chain) → read ((i # w) ∷ trim t) ≡ read (trim ((i # w) ∷ t))
    step 0 w t = drop 0 w (trim t) refl
    step 1 w t = drop 1 w (trim t) refl
    step 2 w t = refl
    step 3 w t = refl
    step (suc (suc (suc (suc n)))) w t = drop (suc (suc (suc (suc n)))) w (trim t) refl

  abstract
    cut : (r : Chain) → read r ≡ read (trim r)
    cut [] = refl
    cut ((i # w) ∷ t) = cong (term (i # w) G.+_) (cut t) ∙ step i w t

  private
    check : (i : ℕ) → True (all (good P1 (shift P2 i)) (R2 i)) →
      read (trim (R2 i)) ≡ fst (A.R.embed (d i)) ∣ part χ v i ∣₂ →
      C.expression (shift P2 i) (R2 i) ≡ ∣ part χ v i ∣₂
    check i g e = A.R.faithful (d i) _ _
      (C.homogeneous (shift P2 i) (R2 i) g ∙ cut (R2 i) ∙ e)

    absent : (i : ℕ) → G.0g ≡ fst (A.R.embed (d i)) ∣ const∙ U (K (d i)) ∣₂
    absent i = sym (pres1 (snd (A.R.embed (d i))))

    eighth : read (trim (R2 8)) ≡ fst (A.R.embed 61) ∣ part χ v 8 ∣₂
    eighth = cong₂ G._+_ (sym (A.R.word-agrees 47 (8 ∷ 4 ∷ 2 ∷ []) ∣ χ ∣₂))
      (G.+IdR _ ∙ sym (A.R.word-agrees 47 (14 ∷ []) ∣ χ ∣₂))
      ∙ sym (pres· (snd (A.R.embed 61)) _ _)
      ∙ cong (fst (A.R.embed 61)) (cong ∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61) refl))

  abstract
    reads : (i : Index) → C.expression (shift P2 (fst i)) (R2 (fst i)) ≡ ∣ part χ v (fst i) ∣₂
    reads (0 , tt) = check 0 tt (absent 0)
    reads (1 , tt) = check 1 tt (absent 1)
    reads (2 , tt) = check 2 tt (G.+IdR _ ∙ sym (A.R.word-agrees 47 (1 ∷ []) ∣ χ ∣₂))
    reads (3 , tt) = check 3 tt (G.+IdR _ ∙ sym (A.R.word-agrees 47 (4 ∷ []) ∣ χ ∣₂))
    reads (4 , tt) = check 4 tt (G.+IdR _ ∙ sym (A.R.word-agrees 51 (1 ∷ []) ∣ v ∣₂))
    reads (5 , tt) = check 5 tt
      (cong₂ G._+_ (sym (A.R.word-agrees 51 (2 ∷ []) ∣ v ∣₂))
        (G.+IdR _ ∙ sym (A.R.word-agrees 47 (4 ∷ 2 ∷ []) ∣ χ ∣₂))
        ∙ sym (pres· (snd (A.R.embed 53)) _ _)
        ∙ cong (fst (A.R.embed 53)) (cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)))
    reads (6 , tt) = check 6 tt
      (cong₂ G._+_ (sym (A.R.word-agrees 51 (8 ∷ []) ∣ v ∣₂))
        (G.+IdR _ ∙ sym (A.R.word-agrees 47 (12 ∷ []) ∣ χ ∣₂))
        ∙ sym (pres· (snd (A.R.embed 59)) _ _)
        ∙ cong (fst (A.R.embed 59)) (cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)))
    reads (7 , tt) = check 7 tt (G.+IdR _ ∙ sym (A.R.word-agrees 47 (10 ∷ 3 ∷ []) ∣ χ ∣₂))
    reads (8 , tt) = check 8 tt eighth
    reads (9 , tt) = check 9 tt
      (cong₂ G._+_ (sym (A.R.word-agrees 51 (8 ∷ 4 ∷ []) ∣ v ∣₂))
        (G.+IdR _ ∙ sym (A.R.word-agrees 47 (16 ∷ []) ∣ χ ∣₂))
        ∙ sym (pres· (snd (A.R.embed 63)) _ _)
        ∙ cong (fst (A.R.embed 63)) (cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)))
    reads (10 , tt) = check 10 tt
      (cong₂ G._+_ (sym (A.R.word-agrees 51 (24 ∷ []) ∣ v ∣₂))
        (G.+IdR _ ∙ sym (A.R.word-agrees 47 (28 ∷ []) ∣ χ ∣₂))
        ∙ sym (pres· (snd (A.R.embed 75)) _ _)
        ∙ cong (fst (A.R.embed 75)) (cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 75) refl)))
