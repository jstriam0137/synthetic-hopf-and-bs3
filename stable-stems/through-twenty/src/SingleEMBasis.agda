{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SingleEMBasis where

-- The stable admissible-word chart as an actual binary basis in
-- each positive output degree, also below the fundamental class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; isSetℕ; inj-m+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Operations
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
open import SteenrodChains using (Word; degree; Admissible)
open import AdamsTerms using (H; module At)
import FreeBinaryFamily as Free

abstract
  below : (X : Pointed₀) (d : ℕ) → isConnected (2 + d) (typ X) → isContr (coHomRed d ℤ/2 X)
  below X d c = 0ₕ∙ d , ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    sym (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ x →
      cong (T.rec (hLevelEM ℤ/2 d) (fst f)) (isContr→isProp c T.∣ x ∣ T.∣ pt X ∣) ∙ snd f)))

K : ℕ → Pointed₀
K n = EM∙ ℤ/2 (suc n)

Words : ℕ → ℕ → Type
Words n d = Σ[ w ∈ Word ] Admissible w × (n + degree w ≡ d)

value : (n d : ℕ) → Words n d → fst (H (K n) (suc d))
value n d t = fst (At.project (K n) d)
  (At.R.Words.evaluate (K n) (fst t) (fst (At.R.embed (K n) (suc n)) ST.∣ idfun∙ (K n) ∣₂))

module Window (n k : ℕ) (h : k < suc n) where
  private
    module R = At (K n) using (retract; project; module R)
    d = n + k

    forget : BasisWord k → Words n d
    forget (w , a , p) = w , a , cong (n +_) p
    restore : Words n d → BasisWord k
    restore (w , a , p) = w , a , inj-m+ {m = n} p
    covers : (i : Words n d) → forget (restore i) ≡ i
    covers (w , a , p) j = w , a , isSetℕ _ _ (cong (n +_) (inj-m+ {m = n} p)) p j

    letter : BasisWord k → fst (H (K n) (suc d))
    letter w = value n d (forget w)
    compare : (w : BasisWord k) → Operations.At.word n k h w ≡ letter w
    compare (w , a , p) = sym (R.retract d (Operations.At.word n k h (w , a , p))) ∙ cong (fst (R.project d))
      (sym (λ i → fst (R.R.embed (q i)) (subst-filler (λ j → coHomRed j ℤ/2 (K n)) q x i))
        ∙ R.R.word-agrees (suc n) w ST.∣ idfun∙ (K n) ∣₂)
      where
      q = Stable.output-degree (suc n) w ∙ cong (suc n +_) p
      x = R.R.reduced-word (suc n) w ST.∣ idfun∙ (K n) ∣₂

    abstract
      data-chart : Σ[ e ∈ AbGroupEquiv (Free.Base.Total (BasisWord k)) (H (K n) (suc d)) ]
        ((w : BasisWord k) → fst (fst e) (fst (Free.Base.basis (BasisWord k) w) true) ≡ letter w)
      data-chart = Operations.At.reduced n k h , λ w → Operations.At.reduced-word n k h w ∙ compare w

    module C = Free.Chart (BasisWord k) (H (K n) (suc d)) letter (fst data-chart) (snd data-chart)

  chart : Σ[ e ∈ AbGroupEquiv (Free.Base.Total (BasisWord k)) (H (K n) (suc d)) ]
    ((w : BasisWord k) → fst (fst e) (fst (Free.Base.basis (BasisWord k) w) true) ≡ letter w)
  chart = data-chart

  generate : Free.At.Generate (Words n d) (H (K n) (suc d)) (value n d)
  generate Q prop z plus q = C.generate Q prop z plus (λ i → q (forget i))

  extend : Free.At.Extend (Words n d) (H (K n) (suc d)) (value n d)
  extend W two f = fst a , λ t →
    cong (λ j → fst (fst a) (value n d j)) (sym (covers t))
      ∙ snd a (restore t) ∙ cong f (covers t)
    where a = C.extend W two (λ i → f (forget i))

FreeAt : ℕ → ℕ → Type₁
FreeAt n d = Free.At.Free (Words n d) (H (K n) (suc d)) (value n d)

abstract
  split : (n d : ℕ) → d < n + suc n → (n ≤ d) ⊎ (d < n) → FreeAt n d
  split n d h (inl (k , p)) = subst (FreeAt n) e (Window.generate n k t , Window.extend n k t)
    where
    e : n + k ≡ d
    e = +-comm n k ∙ p
    t : k < suc n
    t = <-+-cancelˡ {k = n} (subst (_< n + suc n) (sym e) h)
  split n d h (inr p) = (λ Q _ z _ _ x → subst Q (isContr→isProp c _ x) z) ,
    λ W two f → trivGroupHom , λ w →
      Empty.rec (<-irrefl (≤<-trans (subst (n ≤_) (snd (snd w)) ≤SumLeft) p))
    where
    c : isContr (coHomRed (suc d) ℤ/2 (K n))
    c = below (K n) (suc d) (connected-type-≤ _ _
      (suc-≤-suc (suc-≤-suc p)) (isConnectedEM (suc n)))

  free : (n d : ℕ) → d < n + suc n → FreeAt n d
  free n d h = split n d h (splitℕ-≤ n d)
