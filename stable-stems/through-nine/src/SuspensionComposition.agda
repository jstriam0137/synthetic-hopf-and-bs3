{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspensionComposition where

-- Compare composites on the level of homotopy classes. These are
-- iterates of the actual suspension homomorphisms, with no stability
-- hypotheses on the source, middle or target sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed hiding (id)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as T
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (suspFunIdFun; suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedClasses using (normalize)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import HopfLiftDesuspension using (suspend-composite-at)

S : ℕ → Pointed₀
S d = S₊∙ (suc d)

iterate : (n d k : ℕ) → GroupHom (π'Gr n (S d)) (π'Gr (k + n) (S (k + d)))
iterate n d zero = idGroupHom
iterate n d (suc k) = compGroupHom (iterate n d k) (suspMapπ'Hom (k + n))

raise : (m d k : ℕ) → S m →∙ S d → S (k + m) →∙ S (k + d)
raise m d zero f = f
raise m d (suc k) f = suspMap (k + m) (raise m d k f)

private
  abstract
    step : (a b e : ℕ) (g : S b →∙ S e) (x : π' (suc a) (S b)) →
      fst (suspMapπ'Hom a) (fst (π'∘∙Hom a g) x) ≡
      fst (π'∘∙Hom (suc a) (suspMap b g)) (fst (suspMapπ'Hom a) x)
    step a b e g = T.elim (λ _ → T.isSetPathImplicit) λ u →
      cong T.∣_∣₂ (suspend-composite-at b a g u)

module Post (n m d : ℕ) (f : S m →∙ S d) where
  abstract
    natural : (k : ℕ) (x : π' (suc n) (S m)) →
      fst (iterate n d k) (fst (π'∘∙Hom n f) x) ≡
      fst (π'∘∙Hom (k + n) (raise m d k f)) (fst (iterate n m k) x)
    natural zero x = refl
    natural (suc k) x = cong (fst (suspMapπ'Hom (k + n))) (natural k x)
      ∙ step (k + n) (k + m) (k + d) (raise m d k f) (fst (iterate n m k) x)

-- Ordinary suspension on representatives preserves the integer degree.
module Along (m n : ℕ) where
  ordinary : (k : ℕ) → (S m →∙ S n) → S (k + m) →∙ S (k + n)
  ordinary zero f = f
  ordinary (suc k) f = suspFun∙ (fst (ordinary k f))
  G = π'Gr m (S n)
  E = iterate m n

  abstract
    computes : (k : ℕ) (f : S m →∙ S n) →
      fst (E k) ∣ f ∣₂ ≡ ∣ ordinary k f ∣₂
    computes zero f = refl
    computes (suc k) f = cong (fst (suspMapπ'Hom {A = S (k + n)} (k + m)))
      (computes k f) ∙ cong ∣_∣₂ (sym (normalize (k + m) (ordinary k f)))

module Degree (n : ℕ) where
  open Along n n
  id = idfun∙ (S n)
  d = ∙Π id id

  private
    abstract
      identity : (k : ℕ) → ordinary k id ≡ idfun∙ (S (k + n))
      identity zero = refl
      identity (suc k) = cong (λ z → suspFun∙ (fst z)) (identity k) ∙ ΣPathP (suspFunIdFun , refl)

  abstract
    preserves : (k : ℕ) (f : S n →∙ S n) (r : ℤ)
      → ∣ f ∣₂ ≡ r ℤ[ G ]· ∣ id ∣₂
      → ∣ ordinary k f ∣₂ ≡ r ℤ[ π'Gr (k + n) (S (k + n)) ]· ∣ idfun∙ (S (k + n)) ∣₂
    preserves k f r mark = sym (computes k f) ∙ cong (fst (E k)) mark ∙ homPresℤ· (E k) ∣ id ∣₂ r
      ∙ cong (r ℤ[ π'Gr (k + n) (S (k + n)) ]·_)
        (computes k id ∙ cong ∣_∣₂ (identity k))

    double : ∣ d ∣₂ ≡ pos 2 ℤ[ G ]· ∣ id ∣₂
    double = cong (GroupStr._·_ (snd G) ∣ id ∣₂) (sym (GroupStr.·IdR (snd G) ∣ id ∣₂))

    raised : (k : ℕ) → ∣ ordinary k d ∣₂ ≡ pos 2 ℤ[ π'Gr (k + n) (S (k + n)) ]·
      ∣ idfun∙ (S (k + n)) ∣₂
    raised k = preserves k d (pos 2) double

-- On a stable sphere, postcomposing by a pinch multiple of the
-- identity scales every class. No desuspension witness is required.
module StableDegree (s k : ℕ) where
  open import StableStems.Range using (module Stem)
  open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
  open import LowProducts using (module StableRight)
  private
    Y = S₊∙ (Stem.dimension s k)
    G = Stem.G s k
  abstract
    scale : (r : ℕ) (u : Stem.Representative s k) →
      ∣ degree (suc (k + s)) r ∘∙ u ∣₂ ≡ pos r ℤ[ G ]· ∣ u ∣₂
    scale r u = cong (fst pre) (sym (pinchMultiple-class (suc (k + s)) r (idfun∙ Y)))
      ∙ homPresℤ· pre ∣ idfun∙ Y ∣₂ (pos r)
      ∙ cong (pos r ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idʳ u))
      where
      pre : GroupHom (π'Gr (suc (k + s)) Y) G
      pre = StableRight.precompose s k u Y
